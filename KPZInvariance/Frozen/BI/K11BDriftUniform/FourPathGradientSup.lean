module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Basic.ENNReal.Basic

@[expose] public section

open Set
open scoped NNReal ENNReal Topology

namespace KPZInvariance

noncomputable def fourPathGradientSup (T : ℝ≥0)
    (H : {f : ℝ≥0 → EuclideanSpace ℝ (Fin 4) → ℝ //
      ∀ q, q ≤ T → Differentiable ℝ (f q)}) : ℝ≥0∞ :=
  ⨆ q : Iic T, ⨆ x : EuclideanSpace ℝ (Fin 4), ⨆ i : Fin 4,
    ENNReal.ofReal (Real.exp (-(2 * ∑ j : Fin 4, |x j|)) *
      |fderiv ℝ (H.1 q.1) x (EuclideanSpace.basisFun (Fin 4) ℝ i)|)

end KPZInvariance

end
