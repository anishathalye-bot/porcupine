#!/usr/bin/env bash
# Translate porcupine's bitset.go with the pinned Goose and typecheck the
# output against the pinned Perennial. Does not modify the Porcupine package:
# bitset.go is copied into a one-file module so goose does not load
# visualization.go or the tests.

set -euo pipefail

SCRIPT_DIR=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
PORCUPINE_DIR=$(cd "$SCRIPT_DIR/.." && pwd)
# shellcheck disable=SC1091
source "$SCRIPT_DIR/goose-perennial.env"
PREFIX=${GOOSE_LEAN_PREFIX:-/opt/goose-lean}
# shellcheck disable=SC1090
source "$PREFIX/env.sh"

SMOKE=${GOOSE_LEAN_SMOKE_DIR:-$PREFIX/smoke/bitset}
SRC=$SMOKE/src
OUT=$SMOKE/lean

rm -rf "$SMOKE"
mkdir -p "$SRC" "$OUT"
cp "$PORCUPINE_DIR/bitset.go" "$SRC/bitset.go"
cat > "$SRC/go.mod" <<EOF
module github.com/anishathalye/porcupine

go 1.16
EOF

goose -out "$OUT/BitsetSmoke/Code" \
  -lean-root "github.com/anishathalye/porcupine=BitsetSmoke" \
  -dir "$SRC" \
  github.com/anishathalye/porcupine

cat > "$OUT/lean-toolchain" <<EOF
${LEAN_TOOLCHAIN}
EOF
cat > "$OUT/lakefile.toml" <<EOF
name = "bitset_smoke"
defaultTargets = ["BitsetSmoke"]

[[require]]
name = "perennial"
path = "${PERENNIAL_DIR}"

[[lean_lib]]
name = "BitsetSmoke"
globs = ["BitsetSmoke.+"]
EOF

cd "$OUT"
lake build BitsetSmoke
echo "bitset.go translated and typechecked in $OUT"
