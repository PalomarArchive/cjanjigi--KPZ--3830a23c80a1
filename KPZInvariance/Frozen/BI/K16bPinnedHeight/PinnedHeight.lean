module

public import KPZInvariance.Frozen.BI.K18MainTheorem.PositiveProfile
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

namespace KPZInvariance

noncomputable def pinnedHeight (u : PositiveProfile) : C(ℝ, ℝ) where
  toFun x := Real.log (u.1 x) - Real.log (u.1 0)
  continuous_toFun :=
    (u.1.continuous.log (fun x => (u.2 x).ne')).sub continuous_const

end KPZInvariance

end
