# KPZ formalization in Lean

This repository shares an AI-assisted Lean 4 development snapshot for researchers formalizing results on the Kardar–Parisi–Zhang equation, directed polymers, and the directed landscape. The most reusable entry points are the Brownian path and bridge laws in [PathLaws](PathLaws/) and the Gaussian and white-noise foundations in [GaussianAnalysis](GaussianAnalysis/) and [HermiteSobolev](HermiteSobolev/).

**The formalizations are partial.** The snapshot includes unfinished theorem statements with `sorry`. A successful build can include them. Before reusing a result, check its exact assumptions and run `#print axioms` on the declaration. A dependency on `sorryAx` marks an unfinished proof.

- [The directed landscape](docs/directed-landscape.md) explains which parts of Dauvergne–Ortmann–Virág are available, what remains, and where to resume.
- [Paper and library status](docs/status.md) describes coverage across the other campaigns and links to the inventory of unfinished frozen statements.

## Build and inspect

Install [Elan](https://github.com/leanprover/elan). From the repository root, use the pinned Lean version and dependency revisions in [lean-toolchain](lean-toolchain) and [lake-manifest.json](lake-manifest.json).

```sh
lake exe cache get
lake build
```

For a focused build, use `lake build +PathLaws.LastPassage.ContinuumLandscapeLawUniqueness`. Much of the library is organized as individual modules, so import the module containing the declaration you need. To check the axiom closure in a Lean file:

```lean
import PathLaws.LastPassage.ContinuumLandscapeLawUniqueness

#print axioms PathLaws.DL.continuumLandscapeLaw_unique
```

## Snapshot provenance

The Lean source is taken from development commit `251437d1f68dc259ce765edcdb1b08075351641e` at the pause on 13 December 2026. The public snapshot preserves Lean module paths, statements, proofs, and dependency pins.
