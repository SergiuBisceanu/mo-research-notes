# Property (T) for Steinberg groups

## Source and license

The 37 Lean files under `Kazhdan/`, `PropertyT/` and `Steinberg/` are adapted from [SauersML, *Group Approximation*](https://github.com/SauersML/group-approximation/tree/8e2f9299d4cb989ef73d9c5829b2a20864b80dc0/GroupApproximation) at revision [`8e2f9299d4cb989ef73d9c5829b2a20864b80dc0`](https://github.com/SauersML/group-approximation/commit/8e2f9299d4cb989ef73d9c5829b2a20864b80dc0). Each file has the same relative path under the upstream `GroupApproximation/` directory. The source is licensed under the [Apache License, Version 2.0](LICENSE). The accompanying copy matches the [upstream license](https://github.com/SauersML/group-approximation/blob/8e2f9299d4cb989ef73d9c5829b2a20864b80dc0/LICENSE) byte for byte.

The starting point is [the proof of `freeSteinberg_hasKazhdanPropertyT`](https://github.com/SauersML/group-approximation/blob/8e2f9299d4cb989ef73d9c5829b2a20864b80dc0/GroupApproximation/Steinberg/FreePropertyT.lean). We retained the part of its dependency graph needed for property (T) of the Steinberg group of rank three over a free associative algebra on finitely many generators over the field of two elements. We omitted the applications to elementary groups, Leavitt algebras and central extensions.

## Changes

* The port from Lean and mathlib 4.32 to 4.24 keeps the upstream namespaces. Imports, proofs and notation have been adjusted for the older subgroup, group representation, monoid algebra and orthogonal projection APIs. [FixedSubmodule](FixedSubmodule.lean) is a local definition of the subspace fixed by a linear map.
* [OrthogonalRepresentationDecomposition](PropertyT/OrthogonalRepresentationDecomposition.lean) chooses a nonzero invariant subspace of smallest dimension. This gives the irreducible summand used in the induction in every Hilbert-space universe.
* [A2System](PropertyT/A2System.lean) uses generation of a sum root by commutators. The upstream hypothesis required every element to be a single commutator. The proof uses generation alone, which also covers rectangular blocks of unequal sizes. The ordinary rank-three example appears in [Steinberg/A2System](Steinberg/A2System.lean).

## Use in this project

[KazhdanRoots](../../KazhdanRoots.lean) relates the two Steinberg presentations and proves surjectivity of the map from rank three over a matrix algebra. [KazhdanIndex](../../KazhdanIndex.lean) gives property (T) at finite index by induction of orthogonal representations. [Kazhdan](../../Kazhdan.lean) applies both arguments to rank twelve and its congruence kernel. [KazhdanBlocks](../../KazhdanBlocks.lean) and [KazhdanAll](../../KazhdanAll.lean) treat all ranks at least three, including rank five in the one-relation construction.
