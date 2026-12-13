module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Cancellation of integrable real functions under measure-preserving maps. -/

@[expose] public section

open MeasureTheory

namespace PathLaws

/-- An integrable function that changes sign a.e. under a measure-preserving map
has zero integral. This is the cancellation step in [BI-4.1]. -/
theorem integral_eq_zero_of_measurePreserving_neg
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {T : Ω → Ω} {f : Ω → ℝ}
    (hT : MeasurePreserving T P P) (hf : Integrable f P)
    (hneg : (fun ω => f (T ω)) =ᵐ[P] (fun ω => -f ω)) :
    (∫ ω, f ω ∂P) = 0 := by
  -- Transport by invariance of the measure; injectivity is unnecessary.
  have htransport : (∫ ω, f (T ω) ∂P) = ∫ ω, f ω ∂P := by
    rw [← integral_map hT.measurable.aemeasurable
      (hT.map_eq.symm ▸ hf.aestronglyMeasurable), hT.map_eq]
  -- Sign reversal identifies the transported integral with its negative.
  rw [integral_congr_ae hneg, integral_neg] at htransport
  exact (neg_eq_self.mp htransport)

end PathLaws
