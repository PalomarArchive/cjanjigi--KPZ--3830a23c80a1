module

public import KPZInvariance.Frozen.BI.K1Setting.Setting
public import KPZInvariance.Frozen.BI.K4Directional.PolymerGaussianSpace

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace KPZInvariance

noncomputable def polymerGaussianProcess {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (S : Setting P)
    (ζ : Lp ℝ 2 (volume : Measure ℝ) →ₗᵢ[ℝ] Lp ℝ 2 P)
    (h : PolymerGaussianSpace) (ω : Ω) : ℝ :=
  S.W h.fst ω + (ζ h.snd : Ω → ℝ) ω

end KPZInvariance

end
