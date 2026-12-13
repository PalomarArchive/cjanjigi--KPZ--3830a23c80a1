module

public import GreensCDRP.Setting.GreenFunction
public import KPZInvariance.Frozen.BI.K1Setting.InitialProfile
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace KPZInvariance

def IsNormalizedBrownianSuperpositionProfile (z : GreensCDRP.NormalizedGreenFunction)
    (B : C(ℝ, ℝ)) (lam s t : ℝ) (hst : s < t) (U : ℝ → ℝ) : Prop :=
  (∀ x : ℝ,
    Integrable (fun y => GreensCDRP.greenFunction z 1 s y t x hst *
      initialProfile B lam y) (volume : Measure ℝ) ∧
    0 < ∫ y, GreensCDRP.greenFunction z 1 s y t x hst * initialProfile B lam y) ∧
  ∀ x : ℝ, U x =
    (∫ y, GreensCDRP.greenFunction z 1 s y t x hst * initialProfile B lam y) /
    (∫ y, GreensCDRP.greenFunction z 1 s y t 0 hst * initialProfile B lam y)

end KPZInvariance
