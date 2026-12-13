-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZErgodicity.Frozen.AppendixE.CocyclePushforward

import KPZErgodicity.AppendixE.Provider.PushforwardIntegral

@[expose] public section

namespace KPZErgodicity.AppendixE

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

/-- `app:RDS`: the state pushforward acts on bounded Borel tests by composition with `φ`. -/
theorem pushforward_integral
    {Ω : Type*} {X : Type*} [mΩ : MeasurableSpace Ω] [MetricSpace X] [CompleteSpace X]
    [MeasurableSpace X] [BorelSpace X] [PolishSpace X] [Nonempty X]
    {𝔓 : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure 𝔓]
    {B : KPZErgodicity.AppendixE.WhiteNoiseBase 𝔓} (D : Cocycle (X := X) B)
    (t : ℝ≥0) (ω : Ω) (P : ProbabilityMeasure X)
    (Φ : X → ℝ) (hΦ : Measurable Φ) (hbounded : ∃ C : ℝ, ∀ x, |Φ x| ≤ C) :
    Integrable Φ (D.pushforward t ω P : Measure X) ∧
      Integrable (fun x => Φ (D.phi t ω x)) (P : Measure X) ∧
      (∫ x, Φ x ∂(D.pushforward t ω P : Measure X)) =
        ∫ x, Φ (D.phi t ω x) ∂(P : Measure X) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZErgodicity.AppendixE.pushforward_integral_provider D t ω P Φ hΦ hbounded
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZErgodicity.AppendixE

end
-- FROZEN_ANCHOR_SUFFIX_END
