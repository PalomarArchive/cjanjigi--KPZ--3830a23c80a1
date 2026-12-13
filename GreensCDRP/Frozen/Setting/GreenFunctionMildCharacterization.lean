-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GreensCDRP.Frozen.Assumptions.HeatKernel
public import GreensCDRP.Frozen.Assumptions.MildSolution
public import GreensCDRP.Frozen.Assumptions.NoiseFiltration
public import GreensCDRP.Frozen.Assumptions.TimeOrderedQuadruples
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Frozen.Assumptions.WhiteNoise
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Topology.ContinuousOn
import GreensCDRP.Setting.Provider.RnFieldMildGreen

@[expose] public section

namespace GreensCDRP

open MeasureTheory

universe u

theorem greenFunction_mild_characterization :
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ), IsWhiteNoise P W →
    ∀ Z : Ω → C(↥timeOrderedQuadruples × ℝ, ℝ), IsNormalizedGreenField P W Z →
    ∀ s y β : ℝ, β ≠ 0 →
      (∀ U : ℝ → ℝ → Ω → ℝ,
        (∀ (t : ℝ) (h : s < t) (x : ℝ) (ω : Ω),
          U t x ω = heat (t - s) (x - y) * Z ω (⟨(s, y, t, x), h.le⟩, β)) →
        IsMildSolution P W s (noiseFiltration P W s) β (fun t x _ => heat (t - s) (x - y)) U) ∧
      (∀ U : ℝ → ℝ → Ω → ℝ,
        IsMildSolution P W s (noiseFiltration P W s) β (fun t x _ => heat (t - s) (x - y)) U →
        ∀ (t : ℝ) (h : s < t) (x : ℝ),
          U t x =ᵐ[P] fun ω => heat (t - s) (x - y) * Z ω (⟨(s, y, t, x), h.le⟩, β)) ∧
      (∀ U : ℝ → ℝ → Ω → ℝ,
        IsMildSolution P W s (noiseFiltration P W s) β (fun t x _ => heat (t - s) (x - y)) U →
        (∀ᵐ ω ∂P, ContinuousOn (fun p : ℝ × ℝ => U p.1 p.2 ω) (Set.Ioi s ×ˢ Set.univ)) →
        ∀ᵐ ω ∂P, ∀ (t : ℝ) (h : s < t) (x : ℝ),
          U t x ω = heat (t - s) (x - y) * Z ω (⟨(s, y, t, x), h.le⟩, β)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact GreensCDRP.Provider.greenFunction_mild_characterization
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end GreensCDRP

end
-- FROZEN_ANCHOR_SUFFIX_END
