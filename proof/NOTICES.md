# Notices

The proof tree is built from three sources. Each keeps its own license.

## Porcupine

The Go sources under `proof/go/` and the Goose translation under
`proof/PorcupineProof/Code/` are derived from this repository.

Copyright (c) Anish Athalye (me@anishathalye.com)

MIT license, as in `LICENSE.md` at the repository root.

`proof/go/checker.go` is a proof-tree copy. Its only change from the
repository's `checker.go` is a trusted rewrite of the labeled `break loop` in
`checkParallel` into a `done` flag. The repository file is unchanged.

## Holt

The pure developments `proof/PorcupineProof/Theory/Linearizability.lean` and
`proof/PorcupineProof/Bitset.lean` are adapted from mit-pdos/etcd-grove at
`25017256b9ed3589b6a41bf50cabf9fbcd78e354`
(`Proof/github_com/anishathalye/porcupine/Theory.lean` and `Bitset.lean`).

`proof/PorcupineProof/Preprocess/MakeEntries.lean` adapts, from that same
commit, `byTime__Len.lean`, `byTime__Less.lean`, `byTime__Swap.lean`,
`makeEntries.lean`, `Entries.lean` (`rawEntries_facts`, `timeOf_entryOf`,
`entriesFor_of_sorted`), and the `sort.Sort` wrapper in `Proof/sort/Sort.lean`.
The comparison is the same strict weak order. `makeEntries.spec` now asks for
`EntriesFor`, not only a permutation.

`makeEntries.spec` was `ops.length < 2^62`, the operation slice, and
`es.Perm (rawEntries ops)`. It is now `HistOk` (`length < 2^60` and each call
at most its return), `isPkgInit` of `sort`, and post `EntriesFor (histOf ops)`.
Holt's precondition is `isPkgInit` of the porcupine package, from which
`iPkgInit` derives `sort`. This tree has no `IsPkgInit` instance for porcupine,
so the hypothesis is `sort`'s package init.

The `checkSingle` loop cursor follows `searchInv` in that commit's
`Search.lean`: `entry` points at the node of an abstract position `p`, and a
refusal re-establishes the invariant at `p + 1`. The representation is this
tree's linked list, not Holt's `nodesOwn`.

`proof/PorcupineProof/ListLift.lean` adapts, from that same commit,
`Nodes.lean`, `lift.lean`, and `unlift.lean`. `nodesG` and `nodesG_acc` are
Holt's neighbour map on this tree's `linked` list, and `nodesOwn_linked`
shows that map is `linked`. `lift_adjacent_list` and `unlift_adjacent_list`
are the pointer updates when the return is the call's next node, for an
arbitrary suffix. `lift_one_end`, `lift_one_more`, and `lift_one_list` cover
a single node between the call and its return. `linked_follow_open` opens the
last node of a longer gap and puts it back with a new `next`. `lift_gap` and
`unlift_gap` are that case for any suffix after the return. `linked_cursor`
opens the node at an arbitrary prefix, which the search loop uses to read the
cursor at position `p`.

Copyright (c) 2026 Upamanyu Sharma

MIT license, as in that repository's `LICENSE`.

## Iris-Lean

Iris-Lean — Copyright (c) 2022–2026 The Iris-Lean Contributors.

Iris-Lean is licensed under the Apache License, Version 2.0.

## Go standard library

Copyright 2009 The Go Authors.

Redistribution and use in source and binary forms, with or without
modification, are permitted provided that the conditions of the Go BSD-style
license are met (https://go.dev/LICENSE). This covers any model overlay of the
Go standard library the translation depends on.
