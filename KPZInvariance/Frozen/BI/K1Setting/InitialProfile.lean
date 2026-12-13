module

public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section

namespace KPZInvariance

noncomputable def initialProfile (B : C(ℝ, ℝ)) (lam : ℝ) : C(ℝ, ℝ) where
  toFun y := Real.exp (B y + lam * y)
  continuous_toFun := (B.continuous.add (continuous_const.mul continuous_id)).rexp

end KPZInvariance
