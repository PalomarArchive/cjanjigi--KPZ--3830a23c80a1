module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

/-!
# Run 057 item EV: a measurable event of full agreement

If countably many pairs of `m`-measurable real functions agree almost everywhere, there is an
`m`-measurable event of full measure on which every pair agrees everywhere.

Origin: Run 055 (R3, field assembly); intake audit T (Run 057).
-/

public section

namespace GreensCDRP

open MeasureTheory

theorem exists_full_measurable_agreement_event {Ω : Type*}
    {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    (F G : ℕ → Ω → ℝ) (hF : ∀ n, Measurable[m] (F n))
    (hG : ∀ n, Measurable[m] (G n)) (heq : ∀ n, F n =ᵐ[P] G n) :
    ∃ E : Set Ω, MeasurableSet[m] E ∧ P Eᶜ = 0 ∧
      ∀ ω ∈ E, ∀ n, F n ω = G n ω := by
  refine ⟨{ω | ∀ n, F n ω = G n ω}, ?_, ?_, fun _ h => h⟩
  · rw [Set.ofPred_forall]
    refine @MeasurableSet.iInter Ω ℕ m inferInstance _ fun n => ?_
    exact @measurableSet_eq_fun Ω ℝ m inferInstance inferInstance
      (F n) (G n) (hF n) (hG n)
  · exact ae_iff.1 (ae_all_iff.2 heq)

end GreensCDRP

end
