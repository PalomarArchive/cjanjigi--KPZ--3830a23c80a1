module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import PathLaws.Frozen.KH.StochasticDeterministicKernel.DeterministicKernelTriangle

@[expose] public section

open scoped NNReal

namespace PathLaws.StochasticIntegral

def is_c1_deterministic_kernel_on
    (K D : ℝ → ℝ → ℝ) (a b : ℝ≥0) : Prop :=
  ContinuousOn (Function.uncurry K) (deterministicKernelTriangle a b) ∧
  ContinuousOn (Function.uncurry D) (deterministicKernelTriangle a b) ∧
  ∀ s ∈ Set.Icc (a : ℝ) (b : ℝ), ∀ t ∈ Set.Icc s (b : ℝ),
    HasDerivWithinAt (fun r => K r s) (D t s) (Set.Icc s (b : ℝ)) t

end PathLaws.StochasticIntegral

end
