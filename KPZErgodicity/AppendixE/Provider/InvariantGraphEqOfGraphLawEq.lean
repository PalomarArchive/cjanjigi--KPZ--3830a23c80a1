module

public import KPZErgodicity.Frozen.AppendixE.CocycleIsInvariantGraph
public import KPZErgodicity.Frozen.AppendixE.GraphLaw
public import KPZErgodicity.AppendixE.GraphLaws
public import PathLaws.Measure.CountableProbabilityTests
public import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-! Bounded product tests and countable point separation for graph equality (`lm:attr2.ii`). -/

@[expose] public section

namespace KPZErgodicity.AppendixE

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

/-- Bounded product tests identify each graph readout almost surely (`lm:attr2.ii`). -/
theorem graph_readout_ae_eq
    {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (𝔓 : Measure Ω) [IsProbabilityMeasure 𝔓]
    (f g : Ω → X) (hf : Measurable f) (hg : Measurable g)
    (hLaw : graphLaw 𝔓 g hg = graphLaw 𝔓 f hf)
    (Φ : X → ℝ) (hΦ : Measurable Φ) (hb : ∃ C : ℝ, ∀ x, |Φ x| ≤ C) :
    (fun ω => Φ (f ω)) =ᵐ[𝔓] (fun ω => Φ (g ω)) := by
  obtain ⟨C, hC⟩ := hb
  have hi (q : Ω → X) (hq : Measurable q) : Integrable (fun ω => Φ (q ω)) 𝔓 :=
    Integrable.of_bound (hΦ.comp hq).aestronglyMeasurable C
      (ae_of_all _ fun ω => hC (q ω))
  apply Integrable.ae_eq_of_forall_setIntegral_eq _ _ (hi f hf) (hi g hg)
  intro A hA _
  let F : Ω → ℝ := A.indicator (fun _ => 1)
  have htest : Measurable (fun z : Ω × X => F z.1 * Φ z.2) :=
    ((measurable_const.indicator hA).comp measurable_fst).mul (hΦ.comp measurable_snd)
  -- Pull the same bounded product test back through each graph map.
  have heq : (∫ ω, F ω * Φ (f ω) ∂𝔓) = ∫ ω, F ω * Φ (g ω) ∂𝔓 := by
    calc
      _ = ∫ z, F z.1 * Φ z.2 ∂graphLaw 𝔓 f hf :=
        (integral_map (measurable_id.prodMk hf).aemeasurable htest.aestronglyMeasurable).symm
      _ = ∫ z, F z.1 * Φ z.2 ∂graphLaw 𝔓 g hg := by rw [hLaw]
      _ = _ := integral_map (measurable_id.prodMk hg).aemeasurable htest.aestronglyMeasurable
  have hprod (q : Ω → ℝ) : (fun ω => F ω * q ω) = A.indicator q := by
    funext ω
    by_cases hω : ω ∈ A <;> simp [F, hω]
  simpa only [hprod, integral_indicator hA] using heq

/-- `lm:attr2.ii`: invariant graphs with the same joint distribution agree almost surely.
The invariant-graph premise for the competitor is retained as printed. -/
theorem invariant_graph_eq_of_graphLaw_eq_provider
    {Ω : Type*} {X : Type*} [mΩ : MeasurableSpace Ω] [MetricSpace X] [CompleteSpace X]
    [MeasurableSpace X] [BorelSpace X] [PolishSpace X] [Nonempty X]
    {𝔓 : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure 𝔓]
    {B : KPZErgodicity.AppendixE.WhiteNoiseBase 𝔓} (D : Cocycle (X := X) B)
    (f g : Ω → X)
    (hf : D.is_invariant_graph f) (hg : D.is_invariant_graph g)
    (hLaw : graphLaw 𝔓 g hg.1 = graphLaw 𝔓 f hf.1) : f =ᵐ[𝔓] g := by
  -- A countable family of bounded readouts separates points in the Polish state space.
  obtain ⟨Φ, _hΦ, _hi, hdet⟩ := PathLaws.exists_countable_probability_tests (X := X)
  have hread (j : ℕ) := graph_readout_ae_eq 𝔓 f g hf.1 hg.1 hLaw (Φ j)
    (Φ j).continuous.measurable ⟨‖Φ j‖, fun x => (Φ j).norm_coe_le_norm x⟩
  filter_upwards [ae_all_iff.mpr hread] with ω hω
  -- Apply point separation on one common event for all countably many tests.
  have heq : (⟨Measure.dirac (f ω), inferInstance⟩ : ProbabilityMeasure X) =
      ⟨Measure.dirac (g ω), inferInstance⟩ := by
    apply hdet
    intro j
    change (∫ x, Φ j x ∂Measure.dirac (f ω)) = ∫ x, Φ j x ∂Measure.dirac (g ω)
    simpa only [integral_dirac] using hω j
  exact MeasureTheory.dirac_eq_dirac_iff.mp (congrArg ProbabilityMeasure.toMeasure heq)

end KPZErgodicity.AppendixE

end
