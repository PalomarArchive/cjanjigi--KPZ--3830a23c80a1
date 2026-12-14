# KPZ formalization in Lean

This repository shares an AI-assisted Lean 4 development snapshot for researchers formalizing results on the Kardar–Parisi–Zhang equation, directed polymers, and the directed landscape. The most reusable entry points are the Brownian path and bridge laws in [PathLaws](PathLaws/) and the Gaussian and white-noise foundations in [GaussianAnalysis](GaussianAnalysis/) and [HermiteSobolev](HermiteSobolev/).

**The formalizations are partial.** The snapshot includes unfinished theorem statements with `sorry`. A successful build can include them. Before reusing a result, check its exact assumptions and run `#print axioms` on the declaration. A dependency on `sorryAx` marks an unfinished proof.

## Paper catalogue

| Paper | Main results in the Lean snapshot |
| --- | --- |
| [The directed landscape](docs/directed-landscape.md)<br>Duncan Dauvergne, Janosch Ortmann, and Bálint Virág | Brownian last passage and bridge laws, subsequential composition and slab independence, and conditional uniqueness. The Airy-sheet marginal identification remains open. |
| [The Green’s function of the parabolic Anderson model and the continuum directed polymer](docs/guides/greens-cdrp.md)<br>Tom Alberts, Christopher Janjigian, Firas Rassoul-Agha, and Timo Seppäläinen | Regular normalized Green field, initial-measure evolution, continuous polymer laws, and strict total positivity. |
| [Ergodicity and synchronization of the Kardar–Parisi–Zhang equation](docs/guides/kpz-ergodicity.md)<br>Christopher Janjigian, Firas Rassoul-Agha, and Timo Seppäläinen | Expanding-box Green shape, fixed-slope point-limit implications, and scalar Brownian total ergodicity. Original-noise Busemann existence, classification, and simultaneous synchronization remain in progress. The guide follows the 12 May 2026 resubmission. |
| [Jointly invariant measures for the Kardar–Parisi–Zhang equation](docs/guides/kpz-horizon.md)<br>Sean Groathouse, Firas Rassoul-Agha, Timo Seppäläinen, and Evan Sorensen | Finite-projection SHE invariance, two-drift difference laws, and the high-temperature limit. The dense-jumps and full joint classification claims remain open. |
| [Integration by parts and invariant measure for KPZ](docs/guides/brownian-invariance.md)<br>Yu Gu and Jeremy Quastel | Brownian-with-drift invariance in pinned height form, including future-noise and restart companion results. |
| [Sufficient statistics and extreme points](docs/guides/dynkin.md)<br>E. B. Dynkin | H-sufficient decomposition, extremal Gibbs states, and stationary Markov decomposition in discrete and regular real-time settings. |
| [Directed polymers and the quantum Toda lattice](docs/guides/oconnell-toda.md)<br>Neil O’Connell | Zero-drift Markov property and Toda generator in every finite rank, and the first-coordinate polymer identity. The general-drift theorem and explicit spectral entrance density remain open. |
| [Brownian Gibbs property for Airy line ensembles](docs/guides/corwin-hammond-airy.md)<br>Ivan Corwin and Alan Hammond | Fixed-rank nonintersecting Brownian bridge laws and coalescence. The Airy edge limit and limiting Brownian Gibbs property remain open. |
| [KPZ line ensemble](docs/guides/corwin-hammond-kpz.md)<br>Ivan Corwin and Alan Hammond | Finite-rank, first-curve exponential Gibbs resampling and free-bridge domination. The infinite KPZ ensemble remains open. |
| [Viscous shock fluctuations in KPZ](docs/guides/kpz-shocks.md)<br>Alexander Dunlap and Evan Sorensen | Source coverage and dependency plan. The Lean snapshot supplies prerequisite results from the other papers. |

[Coverage key and validation](docs/status.md) · [Notation](docs/notation.md) · [Interactive maps and coverage tables](docs/graphs/README.md) · [Paper dependencies](docs/dependencies.md) · [Continuation guide](docs/continuation.md) · [Unfinished frozen statements](docs/open-statements.md)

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
