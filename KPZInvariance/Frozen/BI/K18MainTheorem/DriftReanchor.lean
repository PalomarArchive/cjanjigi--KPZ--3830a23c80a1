module

public import KPZInvariance.Frozen.BI.K18MainTheorem.PositiveProfile
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section

namespace KPZInvariance

noncomputable def driftReanchor (lam T : ℝ) (u : PositiveProfile) : C(ℝ, ℝ) where
  toFun x := Real.exp (lam * x) * u.1 (x + lam * T) / u.1 (lam * T)
  continuous_toFun :=
    ((continuous_const.mul continuous_id).rexp.mul
      (u.1.continuous.comp (continuous_id.add continuous_const))).div_const _

end KPZInvariance
