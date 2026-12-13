import Lake
open Lake DSL

/-
Lean work for KPZ Boundary. Toolchain, Mathlib pin and compiler options follow
Scott Armstrong's current public libraries (Lean and Mathlib v4.35.0-rc2; see
ORCHESTRATION.md and runs/010). Add a `lean_lib` for each formalized paper when
its first module exists.
-/
package «KPZBoundary» where

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.35.0-rc2"

@[default_target]
lean_lib «MultilineGreen» where
  globs := #[.andSubmodules `MultilineGreen]
  leanOptions := #[
    ⟨`autoImplicit, false⟩,
    ⟨`relaxedAutoImplicit, false⟩,
    ⟨`linter.unusedVariables, true⟩,
    ⟨`linter.unusedSectionVars, true⟩,
    ⟨`linter.unusedSimpArgs, true⟩,
    ⟨`linter.unnecessarySimpa, true⟩,
    ⟨`linter.deprecated, true⟩
  ]

/- General Gaussian analysis (isonormal processes, white noise, multiple Wiener–Itô
integrals, Gaussian concentration). Imports only Mathlib; to move to its own repository
later (author decisions, Runs 066 and 074). Same options as above. -/
@[default_target]
lean_lib «GaussianAnalysis» where
  globs := #[.andSubmodules `GaussianAnalysis]
  leanOptions := #[
    ⟨`autoImplicit, false⟩,
    ⟨`relaxedAutoImplicit, false⟩,
    ⟨`linter.unusedVariables, true⟩,
    ⟨`linter.unusedSectionVars, true⟩,
    ⟨`linter.unusedSimpArgs, true⟩,
    ⟨`linter.unnecessarySimpa, true⟩,
    ⟨`linter.deprecated, true⟩
  ]

/- Simple random walks on ℤ: positions, probabilities, bridges and their local limits.
Imports only Mathlib; to move to its own repository later (author decision, Run 087).
Same options as above. -/
@[default_target]
lean_lib «RandomWalk» where
  globs := #[.andSubmodules `RandomWalk]
  leanOptions := #[
    ⟨`autoImplicit, false⟩,
    ⟨`relaxedAutoImplicit, false⟩,
    ⟨`linter.unusedVariables, true⟩,
    ⟨`linter.unusedSectionVars, true⟩,
    ⟨`linter.unusedSimpArgs, true⟩,
    ⟨`linter.unnecessarySimpa, true⟩,
    ⟨`linter.deprecated, true⟩
  ]

/- The scalar CDRP Green's function paper (arXiv:2208.11255v3); library name decided in
Run 011, first modules in Run 017. Same options as above. -/
@[default_target]
lean_lib «GreensCDRP» where
  globs := #[.andSubmodules `GreensCDRP]
  leanOptions := #[
    ⟨`autoImplicit, false⟩,
    ⟨`relaxedAutoImplicit, false⟩,
    ⟨`linter.unusedVariables, true⟩,
    ⟨`linter.unusedSectionVars, true⟩,
    ⟨`linter.unusedSimpArgs, true⟩,
    ⟨`linter.unnecessarySimpa, true⟩,
    ⟨`linter.deprecated, true⟩
  ]

/- General path-law foundations. Imports only Mathlib; name selected by the author in Run 126. -/
@[default_target]
lean_lib «PathLaws» where
  globs := #[.andSubmodules `PathLaws]
  leanOptions := #[
    ⟨`autoImplicit, false⟩,
    ⟨`relaxedAutoImplicit, false⟩,
    ⟨`linter.unusedVariables, true⟩,
    ⟨`linter.unusedSectionVars, true⟩,
    ⟨`linter.unusedSimpArgs, true⟩,
    ⟨`linter.unnecessarySimpa, true⟩,
    ⟨`linter.deprecated, true⟩
  ]

/- The KPZ ergodicity and synchronization paper (May 2026 resubmission); appendices first.
Same options as above. -/
@[default_target]
lean_lib «KPZErgodicity» where
  globs := #[.andSubmodules `KPZErgodicity]
  leanOptions := #[
    ⟨`autoImplicit, false⟩,
    ⟨`relaxedAutoImplicit, false⟩,
    ⟨`linter.unusedVariables, true⟩,
    ⟨`linter.unusedSectionVars, true⟩,
    ⟨`linter.unusedSimpArgs, true⟩,
    ⟨`linter.unnecessarySimpa, true⟩,
    ⟨`linter.deprecated, true⟩
  ]

/- General functional-analysis library: Hermite functions, the Hermite–Sobolev space and the Gaussian white-noise measure on its dual (Appendix A of the KPZ ergodicity paper). Imports only Mathlib. Same options as above. -/
@[default_target]
lean_lib «HermiteSobolev» where
  globs := #[.andSubmodules `HermiteSobolev]
  leanOptions := #[
    ⟨`autoImplicit, false⟩,
    ⟨`relaxedAutoImplicit, false⟩,
    ⟨`linter.unusedVariables, true⟩,
    ⟨`linter.unusedSectionVars, true⟩,
    ⟨`linter.unusedSimpArgs, true⟩,
    ⟨`linter.unnecessarySimpa, true⟩,
    ⟨`linter.deprecated, true⟩
  ]

/- General ergodic theory (Mathlib only): maximal and pointwise ergodic theorems, factors, invariant versions, mean ergodic theorems, shape theorems for cocycles. Same options as above. -/
@[default_target]
lean_lib «ErgodicTheory» where
  globs := #[.andSubmodules `ErgodicTheory]
  leanOptions := #[
    ⟨`autoImplicit, false⟩,
    ⟨`relaxedAutoImplicit, false⟩,
    ⟨`linter.unusedVariables, true⟩,
    ⟨`linter.unusedSectionVars, true⟩,
    ⟨`linter.unusedSimpArgs, true⟩,
    ⟨`linter.unnecessarySimpa, true⟩,
    ⟨`linter.deprecated, true⟩
  ]

/- General random dynamical systems (Mathlib only, may import ErgodicTheory): cocycles over measure-preserving flows, invariant graphs, pullback attractors, synchronization. Same options as above. -/
@[default_target]
lean_lib «RandomDynamicalSystems» where
  globs := #[.andSubmodules `RandomDynamicalSystems]
  leanOptions := #[
    ⟨`autoImplicit, false⟩,
    ⟨`relaxedAutoImplicit, false⟩,
    ⟨`linter.unusedVariables, true⟩,
    ⟨`linter.unusedSectionVars, true⟩,
    ⟨`linter.unusedSimpArgs, true⟩,
    ⟨`linter.unnecessarySimpa, true⟩,
    ⟨`linter.deprecated, true⟩
  ]

/- The KPZ horizon paper (Groathouse–Rassoul-Agha–Seppäläinen–Sorensen, jointly invariant measures for the KPZ equation, arXiv:2309.17276v3), with Zhang's one-level Burke input (arXiv:2609.18214). Same options as above. -/
@[default_target]
lean_lib «KPZHorizon» where
  globs := #[.andSubmodules `KPZHorizon]
  leanOptions := #[
    ⟨`autoImplicit, false⟩,
    ⟨`relaxedAutoImplicit, false⟩,
    ⟨`linter.unusedVariables, true⟩,
    ⟨`linter.unusedSectionVars, true⟩,
    ⟨`linter.unusedSimpArgs, true⟩,
    ⟨`linter.unnecessarySimpa, true⟩,
    ⟨`linter.deprecated, true⟩
  ]

/- Brownian invariance for KPZ: the Gu–Quastel integration-by-parts proof (arXiv:2409.08465v2) with the referee's repairs (campaign brownian-invariance). Same options as above. -/
@[default_target]
lean_lib «KPZInvariance» where
  globs := #[.andSubmodules `KPZInvariance]
  leanOptions := #[
    ⟨`autoImplicit, false⟩,
    ⟨`relaxedAutoImplicit, false⟩,
    ⟨`linter.unusedVariables, true⟩,
    ⟨`linter.unusedSectionVars, true⟩,
    ⟨`linter.unusedSimpArgs, true⟩,
    ⟨`linter.unnecessarySimpa, true⟩,
    ⟨`linter.deprecated, true⟩
  ]

/- Extreme points and sufficient statistics: a general, Mathlib-only library following E. B. Dynkin, Sufficient statistics and extreme points, Ann. Probab. 6 (1978) 705–730 (barycentres, H-sufficient statistics, ergodic decomposition and its applications). Same options as above. -/
@[default_target]
lean_lib «ExtremeDecomposition» where
  globs := #[.andSubmodules `ExtremeDecomposition]
  leanOptions := #[
    ⟨`autoImplicit, false⟩,
    ⟨`relaxedAutoImplicit, false⟩,
    ⟨`linter.unusedVariables, true⟩,
    ⟨`linter.unusedSectionVars, true⟩,
    ⟨`linter.unusedSimpArgs, true⟩,
    ⟨`linter.unnecessarySimpa, true⟩,
    ⟨`linter.deprecated, true⟩
  ]
