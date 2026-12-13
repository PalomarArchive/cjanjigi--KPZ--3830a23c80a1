-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZErgodicity.Frozen.AppendixC.Green
public import KPZErgodicity.Frozen.AppendixC.PositiveFiniteIntegral
public import GreensCDRP.Frozen.Assumptions.WhiteNoise
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField

import KPZErgodicity.AppendixC.Provider.ComparisonPrinciple

@[expose] public section

namespace KPZErgodicity.AppendixC

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

/-- `lm:comp`: one measurable probability-one event supports all the ordered
point comparisons and both pairs of weighted half-line comparisons. -/
theorem comparison_principle {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ)
    (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω) (hZ : GreensCDRP.IsNormalizedGreenField P W Z) :
    ∃ Ω₀ : Set Ω, MeasurableSet Ω₀ ∧ P Ω₀ = 1 ∧ ∀ ω ∈ Ω₀,
      -- crossing
      (∀ (x y : ℝ), x < y → ∀ (s t : ℝ) (hst : s < t) (v w : ℝ), v < w →
        green (Z ω) s v t y hst / green (Z ω) s v t x hst <
          green (Z ω) s w t y hst / green (Z ω) s w t x hst) ∧
      -- comp
      (∀ (x y : ℝ), x < y → ∀ (s t : ℝ) (hst : s < t) (z : ℝ) (f : ℝ → ℝ),
        (∀ u, 0 ≤ f u) →
        positive_finite_integral (fun w => green (Z ω) s w t y hst * f w) (Iic z) →
        positive_finite_integral (fun w => green (Z ω) s w t x hst * f w) (Iic z) →
        positive_finite_integral (fun w => green (Z ω) s w t y hst * f w) (Ici z) →
        positive_finite_integral (fun w => green (Z ω) s w t x hst * f w) (Ici z) →
        (∫ w in Iic z, green (Z ω) s w t y hst * f w) /
            (∫ w in Iic z, green (Z ω) s w t x hst * f w) <
          green (Z ω) s z t y hst / green (Z ω) s z t x hst ∧
        green (Z ω) s z t y hst / green (Z ω) s z t x hst <
          (∫ w in Ici z, green (Z ω) s w t y hst * f w) /
            (∫ w in Ici z, green (Z ω) s w t x hst * f w)) ∧
      -- comp2
      (∀ (v z : ℝ), v < z → ∀ (s t : ℝ) (hst : s < t) (x : ℝ) (f : ℝ → ℝ),
        (∀ u, 0 ≤ f u) →
        positive_finite_integral (fun u => green (Z ω) s z t u hst * f u) (Iic x) →
        positive_finite_integral (fun u => green (Z ω) s v t u hst * f u) (Iic x) →
        positive_finite_integral (fun u => green (Z ω) s z t u hst * f u) (Ici x) →
        positive_finite_integral (fun u => green (Z ω) s v t u hst * f u) (Ici x) →
        (∫ u in Iic x, green (Z ω) s z t u hst * f u) /
            (∫ u in Iic x, green (Z ω) s v t u hst * f u) <
          green (Z ω) s z t x hst / green (Z ω) s v t x hst ∧
        green (Z ω) s z t x hst / green (Z ω) s v t x hst <
          (∫ u in Ici x, green (Z ω) s z t u hst * f u) /
            (∫ u in Ici x, green (Z ω) s v t u hst * f u)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZErgodicity.AppendixC.comparison_principle_provider P W hW Z hZ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZErgodicity.AppendixC

end
-- FROZEN_ANCHOR_SUFFIX_END
