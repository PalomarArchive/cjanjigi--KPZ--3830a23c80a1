module

public import KPZErgodicity.Frozen.AppendixE.CocyclePushforward
public import Mathlib.MeasureTheory.Integral.IntegrableOn

@[expose] public section

namespace KPZErgodicity.AppendixE

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

/-- `app:RDS`: bounded Borel tests of the state pushforward are integrated by composition. -/
theorem pushforward_integral_provider
    {Ω : Type*} {X : Type*} [mΩ : MeasurableSpace Ω] [MetricSpace X] [CompleteSpace X]
    [MeasurableSpace X] [BorelSpace X] [PolishSpace X] [Nonempty X]
    {𝔓 : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure 𝔓]
    {B : KPZErgodicity.AppendixE.WhiteNoiseBase 𝔓} (D : Cocycle (X := X) B)
    (t : ℝ≥0) (ω : Ω) (P : ProbabilityMeasure X)
    (Φ : X → ℝ) (hΦ : Measurable Φ) (hbounded : ∃ C : ℝ, ∀ x, |Φ x| ≤ C) :
    Integrable Φ (D.pushforward t ω P : Measure X) ∧
      Integrable (fun x => Φ (D.phi t ω x)) (P : Measure X) ∧
      (∫ x, Φ x ∂(D.pushforward t ω P : Measure X)) =
        ∫ x, Φ (D.phi t ω x) ∂(P : Measure X) := by
  -- A section of the slab-measurable evolution is measurable in the state.
  have hphi : Measurable (D.phi t ω) :=
    (D.phi_measurable t).comp (measurable_const.prodMk measurable_id)
  obtain ⟨C, hC⟩ := hbounded
  -- Boundedness supplies both integrability conditions.
  have hleft : Integrable Φ (D.pushforward t ω P : Measure X) :=
    Integrable.of_bound hΦ.aestronglyMeasurable C
      (ae_of_all _ fun x => (Real.norm_eq_abs (Φ x)) ▸ hC x)
  have hright : Integrable (fun x => Φ (D.phi t ω x)) (P : Measure X) :=
    Integrable.of_bound (hΦ.comp hphi).aestronglyMeasurable C
      (ae_of_all _ fun x => (Real.norm_eq_abs (Φ (D.phi t ω x))) ▸ hC _)
  -- Apply the change-of-variables identity for the image measure.
  exact ⟨hleft, hright, integral_map hphi.aemeasurable hΦ.aestronglyMeasurable⟩

end KPZErgodicity.AppendixE

end
