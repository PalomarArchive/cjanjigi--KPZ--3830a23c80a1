module

public import GreensCDRP.Setting.GreenFunction
public import KPZInvariance.Frozen.BI.K17bSlice.CicmSlice
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace KPZInvariance

def IsNormalizedSliceSuperpositionProfile (z : GreensCDRP.NormalizedGreenFunction)
    (u : CicmSlice) (s t : ℝ) (hst : s < t) (v : ℝ → ℝ) : Prop :=
  (∀ x : ℝ,
    Integrable (fun y => GreensCDRP.greenFunction z 1 s y t x hst * u.1.1 y)
      (volume : Measure ℝ) ∧
    0 < ∫ y, GreensCDRP.greenFunction z 1 s y t x hst * u.1.1 y) ∧
  ∀ x : ℝ, v x =
    (∫ y, GreensCDRP.greenFunction z 1 s y t x hst * u.1.1 y) /
    (∫ y, GreensCDRP.greenFunction z 1 s y t 0 hst * u.1.1 y)

end KPZInvariance
