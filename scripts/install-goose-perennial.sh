#!/usr/bin/env bash
# Install the Go, Lean, Goose, and Perennial toolchains used to translate and
# prove Porcupine. Pins are in scripts/goose-perennial.env, next to this file.
#
# Idempotent: a second run keeps an existing checkout and oleans in place.
# The first lake build is timed and written to $GOOSE_LEAN_PREFIX/cold-build.log.
#
# This does not modify Porcupine's checker or public API, and it does not
# clone etcd-grove.

set -euo pipefail

SCRIPT_DIR=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
# shellcheck disable=SC1091
source "$SCRIPT_DIR/goose-perennial.env"

PREFIX=${GOOSE_LEAN_PREFIX:-/opt/goose-lean}
GO_PORCUPINE_DIR=$PREFIX/go/$GO_PORCUPINE_VERSION
GO_GOOSE_DIR=$PREFIX/go/$GO_GOOSE_VERSION
PERENNIAL_DIR=$PREFIX/perennial
ENV_SH=$PREFIX/env.sh
COLD_LOG=$PREFIX/cold-build.log
VERSIONS=$PREFIX/versions.txt
LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-2}

log() { printf '==> %s\n' "$*"; }
die() { printf 'error: %s\n' "$*" >&2; exit 1; }

need_sudo() {
  if [[ ${EUID:-$(id -u)} -eq 0 ]]; then
    "$@"
  else
    sudo "$@"
  fi
}

sha256_file() {
  sha256sum "$1" | awk '{print $1}'
}

install_gmp() {
  if dpkg -s libgmp-dev >/dev/null 2>&1; then
    return 0
  fi
  log "installing libgmp-dev (leanc links against gmp)"
  need_sudo apt-get update
  need_sudo apt-get install -y libgmp-dev
}

fetch_tarball() {
  local url=$1 dest=$2 sha=$3
  if [[ -f $dest ]] && [[ $(sha256_file "$dest") == "$sha" ]]; then
    return 0
  fi
  log "downloading $url"
  curl -fL --retry 5 --retry-delay 2 -o "$dest.partial" "$url"
  local got
  got=$(sha256_file "$dest.partial")
  [[ $got == "$sha" ]] || die "checksum mismatch for $url: got $got want $sha"
  mv "$dest.partial" "$dest"
}

install_go() {
  local version=$1 sha=$2 dest=$3
  local archive=$PREFIX/src/go${version}.linux-amd64.tar.gz
  if [[ -x $dest/bin/go ]] && [[ $($dest/bin/go version 2>/dev/null || true) == *"go${version} "* ]]; then
    log "Go $version already installed at $dest"
    return 0
  fi
  fetch_tarball "https://go.dev/dl/go${version}.linux-amd64.tar.gz" "$archive" "$sha"
  rm -rf "$dest"
  mkdir -p "$dest"
  tar -C "$dest" --strip-components=1 -xzf "$archive"
  [[ $($dest/bin/go version) == *"go${version} "* ]] || die "Go $version failed to install"
}

install_elan() {
  # shellcheck disable=SC1090
  [[ -f $HOME/.elan/env ]] && source "$HOME/.elan/env"
  if command -v elan >/dev/null 2>&1; then
    log "elan already on PATH: $(elan --version)"
  else
    local archive=$PREFIX/src/elan-${ELAN_VERSION}-x86_64-unknown-linux-gnu.tar.gz
    local url=https://github.com/leanprover/elan/releases/download/${ELAN_VERSION}/elan-x86_64-unknown-linux-gnu.tar.gz
    log "downloading elan $ELAN_VERSION"
    curl -fL --retry 5 --retry-delay 2 -o "$archive" "$url"
    local unpack=$PREFIX/src/elan-${ELAN_VERSION}
    rm -rf "$unpack"
    mkdir -p "$unpack"
    tar -C "$unpack" -xzf "$archive"
    local init
    init=$(find "$unpack" -type f -name 'elan-init' -print -quit)
    [[ -n $init ]] || die "elan-init not found in $url"
    "$init" -y --default-toolchain none
    # shellcheck disable=SC1090
    source "$HOME/.elan/env"
  fi
  command -v elan >/dev/null 2>&1 || die "elan is not on PATH after install"
  log "installing Lean toolchain $LEAN_TOOLCHAIN"
  elan toolchain install "$LEAN_TOOLCHAIN"
  elan default "$LEAN_TOOLCHAIN"
  command -v lake >/dev/null 2>&1 || die "lake was not installed with $LEAN_TOOLCHAIN"
}

clone_perennial() {
  if [[ -d $PERENNIAL_DIR/.git ]] || [[ -f $PERENNIAL_DIR/.git ]]; then
    if git -C "$PERENNIAL_DIR" rev-parse --verify HEAD >/dev/null 2>&1; then
      local have
      have=$(git -C "$PERENNIAL_DIR" rev-parse HEAD)
      if [[ $have == "$PERENNIAL_COMMIT" ]]; then
        log "Perennial already at $PERENNIAL_COMMIT"
        return 0
      fi
      die "Perennial checkout at $PERENNIAL_DIR is $have, not pinned $PERENNIAL_COMMIT"
    fi
    log "resuming incomplete Perennial fetch"
  else
    log "fetching Perennial $PERENNIAL_COMMIT"
    mkdir -p "$PERENNIAL_DIR"
    git -C "$PERENNIAL_DIR" init
    git -C "$PERENNIAL_DIR" remote add origin "$PERENNIAL_URL"
  fi
  git -C "$PERENNIAL_DIR" fetch --depth 1 origin "$PERENNIAL_COMMIT"
  git -C "$PERENNIAL_DIR" checkout --detach FETCH_HEAD
  local have pinned
  have=$(git -C "$PERENNIAL_DIR" rev-parse HEAD)
  [[ $have == "$PERENNIAL_COMMIT" ]] || die "checkout is $have, want $PERENNIAL_COMMIT"
  pinned=$(tr -d '[:space:]' < "$PERENNIAL_DIR/lean-toolchain")
  [[ $pinned == "$LEAN_TOOLCHAIN" ]] || die "lean-toolchain is '$pinned', want '$LEAN_TOOLCHAIN'"
}

install_goose() {
  # shellcheck disable=SC1090
  source "$HOME/.elan/env"
  export PATH=$GO_GOOSE_DIR/bin:$PATH
  export GOTOOLCHAIN=local
  export GO111MODULE=on
  export GOPROXY=${GOPROXY:-https://proxy.golang.org,direct}
  export GOSUMDB=${GOSUMDB:-sum.golang.org}
  export GOPATH=$PREFIX/gopath
  export GOBIN=$PREFIX/bin
  export GOCACHE=$PREFIX/gocache
  mkdir -p "$GOBIN" "$GOPATH" "$GOCACHE"
  local got
  got=$(go version | awk '{print $3}')
  [[ $got == "go${GO_GOOSE_VERSION}" ]] || die "goose build requires go${GO_GOOSE_VERSION}, got $got"
  log "building goose and proofgen from Perennial $GOOSE_COMMIT (in-tree goose/)"
  (
    cd "$PERENNIAL_DIR"
    go install ./goose/cmd/goose ./goose/cmd/proofgen
  )
  [[ -x $GOBIN/goose ]] || die "goose binary missing at $GOBIN/goose"
}

write_env() {
  cat > "$ENV_SH" <<EOF
# Generated by scripts/install-goose-perennial.sh. Source this file.
export GOOSE_LEAN_PREFIX=$(printf '%q' "$PREFIX")
export PERENNIAL_DIR=$(printf '%q' "$PERENNIAL_DIR")
export GOROOT_PORCUPINE=$(printf '%q' "$GO_PORCUPINE_DIR")
export GOROOT_GOOSE=$(printf '%q' "$GO_GOOSE_DIR")
export GOPATH=$(printf '%q' "$PREFIX/gopath")
export GOBIN=$(printf '%q' "$PREFIX/bin")
export GOCACHE=$(printf '%q' "$PREFIX/gocache")
export GOTOOLCHAIN=local
export GO111MODULE=on
export PATH="\$GOROOT_GOOSE/bin:\$GOBIN:\$HOME/.elan/bin:\$PATH"
# Porcupine's go.mod toolchain (go 1.16): \$GOROOT_PORCUPINE/bin/go
EOF
  log "wrote $ENV_SH"
}

try_lake_cache() {
  local help start end rc
  help=$(lake --help 2>&1 || true)
  printf '%s\n' "$help" > "$PREFIX/lake-help.txt"
  if ! grep -Eq '^  cache([[:space:]]|$)' <<<"$help"; then
    log "no Lake cache command on this toolchain; building oleans from source"
    printf 'no Lake cache command\n' > "$PREFIX/lake-cache-time.txt"
    return 0
  fi
  log "lake cache get (Reservoir for packages that publish oleans)"
  start=$(date +%s)
  set +e
  lake cache get
  rc=$?
  set -e
  end=$(date +%s)
  {
    echo "command=lake cache get"
    echo "exit=$rc"
    echo "wall_seconds=$((end - start))"
  } > "$PREFIX/lake-cache-time.txt"
  if [[ $rc -ne 0 ]]; then
    log "lake cache get exited $rc after $((end - start))s (continuing with a source build)"
  else
    log "lake cache get finished in $((end - start))s"
  fi
}

build_perennial() {
  # shellcheck disable=SC1090
  source "$HOME/.elan/env"
  cd "$PERENNIAL_DIR"
  # `lake update` re-resolves requires and can move commits. `lake env`
  # only materializes the locked lake-manifest.json revisions.
  log "fetching locked Lake packages (iris-lean, batteries, Qq)"
  lake env true
  local iris_head=""
  if [[ -d .lake/packages/iris ]]; then
    iris_head=$(git -C .lake/packages/iris rev-parse HEAD 2>/dev/null || true)
  fi
  if [[ -z $iris_head ]]; then
    iris_head=$(python3 - <<'PY'
import json
m=json.load(open("lake-manifest.json"))
for p in m["packages"]:
    if p["name"]=="iris":
        print(p["rev"])
PY
)
  fi
  [[ $iris_head == "$IRIS_LEAN_COMMIT" ]] || die "iris-lean resolved to $iris_head, want $IRIS_LEAN_COMMIT"

  local cold=0
  if [[ ! -d .lake/build/lib/lean ]]; then
    cold=1
  fi
  try_lake_cache
  # Lake 5 has no -j. LEAN_NUM_THREADS sizes Lean's thread pool, which schedules
  # Lake's async jobs, so this is the parallelism cap. `Perennial` is the
  # framework import closure (Perennial.lean). `@iris` is iris-lean's default
  # library. `--try-cache` downloads oleans for packages Reservoir has built.
  log "lake build --try-cache Perennial @iris (LEAN_NUM_THREADS=$LEAN_NUM_THREADS)"
  export LEAN_NUM_THREADS
  local start end elapsed
  start=$(date +%s)
  lake build --try-cache Perennial @iris
  end=$(date +%s)
  elapsed=$((end - start))
  {
    echo "cold=$cold"
    echo "lean_num_threads=$LEAN_NUM_THREADS"
    echo "targets=Perennial @iris"
    echo "wall_seconds=$elapsed"
    echo "started_unix=$start"
    echo "finished_unix=$end"
    echo "perennial_commit=$PERENNIAL_COMMIT"
    echo "iris_lean_commit=$iris_head"
    echo "lean_toolchain=$LEAN_TOOLCHAIN"
  } > "$COLD_LOG"
  cp "$COLD_LOG" "$PREFIX/lake-build-time.txt"
  if [[ $cold -eq 1 ]]; then
    log "cold build finished in ${elapsed}s (details in $COLD_LOG)"
  else
    log "build finished in ${elapsed}s; oleans were already present, so this was not a cold build"
  fi
}

write_versions() {
  # shellcheck disable=SC1090
  source "$HOME/.elan/env"
  export PATH=$GO_GOOSE_DIR/bin:$GO_PORCUPINE_DIR/bin:$PREFIX/bin:$PATH
  {
    echo "go_porcupine: $($GO_PORCUPINE_DIR/bin/go version)"
    echo "go_goose: $($GO_GOOSE_DIR/bin/go version)"
    echo "elan: $(elan --version)"
    echo "lean: $(lean --version)"
    echo "lake: $(lake --version)"
    echo "goose_binary: $PREFIX/bin/goose"
    echo "goose_module: $(go version -m "$PREFIX/bin/goose" | awk -F '\t' '$2=="mod" {print $3, $4}')"
    echo "proofgen_binary: $PREFIX/bin/proofgen"
    echo "goose_commit: $GOOSE_COMMIT"
    echo "perennial_commit: $(git -C "$PERENNIAL_DIR" rev-parse HEAD)"
    echo "iris_lean_commit: $IRIS_LEAN_COMMIT"
    echo "lean_toolchain_file: $(tr -d '[:space:]' < "$PERENNIAL_DIR/lean-toolchain")"
  } > "$VERSIONS"
  log "wrote $VERSIONS"
}

main() {
  mkdir -p "$PREFIX/src" "$PREFIX/bin"
  install_gmp
  install_go "$GO_PORCUPINE_VERSION" "$GO_PORCUPINE_SHA256" "$GO_PORCUPINE_DIR"
  install_go "$GO_GOOSE_VERSION" "$GO_GOOSE_SHA256" "$GO_GOOSE_DIR"
  install_elan
  clone_perennial
  install_goose
  write_env
  build_perennial
  write_versions
  log "done. Source $ENV_SH before using goose, lake, or the Goose Go toolchain."
  log "Porcupine's Go ${GO_PORCUPINE_VERSION} is at $GO_PORCUPINE_DIR/bin/go and is not first on PATH."
}

main "$@"
