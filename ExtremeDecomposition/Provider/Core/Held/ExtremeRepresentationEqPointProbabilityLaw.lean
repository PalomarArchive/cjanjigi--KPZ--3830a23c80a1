module

public import ExtremeDecomposition.Frozen.Core.Barycentre.ExtremePoints
public import ExtremeDecomposition.Frozen.Core.Barycentre.IsConcentratedOn
public import ExtremeDecomposition.Provider.Core.Held.IsExtremePointAllProbabilitiesIffMemZeroOneLaws
public import ExtremeDecomposition.Provider.Core.Held.ZeroOneRepresentationEqPointProbabilityLaw
import Mathlib.MeasureTheory.Integral.Lebesgue.Map

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace ExtremeDecomposition

/-- Dynkin §2.3(v), (2.3): a representing law concentrated on the extreme
probabilities is the pushforward of its barycentre along the point-probability map. -/
theorem extreme_representation_eq_pointProbability_law_provider {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace.CountablyGenerated Ω] (P : ProbabilityMeasure Ω)
    (μ : ProbabilityMeasure (Set.univ : Set (ProbabilityMeasure Ω)))
    (hμ : IsConcentratedOn μ {R | R.val ∈ extremePoints Set.univ})
    (hP : IsBarycentre Set.univ μ P) :
    (μ : Measure (Set.univ : Set (ProbabilityMeasure Ω))) =
      Measure.map (fun ω : Ω => (⟨pointProbability ω, Set.mem_univ _⟩ :
        (Set.univ : Set (ProbabilityMeasure Ω)))) (P : Measure Ω) := by
  classical
  -- Extreme rows are zero-one laws almost surely, by §2.3(ii), (iv).
  have hrows : ∀ᵐ R ∂(μ : Measure (Set.univ : Set (ProbabilityMeasure Ω))),
      R.val ∈ zeroOneLaws := by
    filter_upwards [hμ] with R hR
    exact (isExtremePoint_all_probabilities_iff_mem_zeroOneLaws_provider R.val).1 hR
  have hne : (zeroOneLaws : Set (ProbabilityMeasure Ω)).Nonempty := by
    obtain ⟨R, hR⟩ := hrows.exists
    exact ⟨R.val, hR⟩
  -- The library patch uses a measurable full subset and a fixed row on its null remainder.
  obtain ⟨g, hg, hgrange, heq⟩ :=
    (measurable_subtype_coe.aemeasurable).exists_ae_eq_range_subset hrows hne
  let f : ↥(Set.univ : Set (ProbabilityMeasure Ω)) → zeroOneLaws :=
    fun R => ⟨g R, hgrange (mem_range_self R)⟩
  have hf : Measurable f := hg.subtype_mk
  have hfrow : ∀ᵐ R ∂(μ : Measure (Set.univ : Set (ProbabilityMeasure Ω))),
      (f R).val = R.val := heq.symm
  let ν : ProbabilityMeasure (zeroOneLaws : Set (ProbabilityMeasure Ω)) := μ.map f
  -- Evaluations of the patched law have the same barycentre.
  have hbary : IsBarycentre zeroOneLaws ν P := by
    intro A hA
    have heval : Measurable (fun R : (zeroOneLaws : Set (ProbabilityMeasure Ω)) =>
        (R.val : Measure Ω) A) :=
      (Measure.measurable_coe hA).comp
        (measurable_subtype_coe.comp measurable_subtype_coe)
    refine ⟨heval, ?_⟩
    change (P : Measure Ω) A = ∫⁻ R, (R.val : Measure Ω) A
      ∂(μ.map f : Measure (zeroOneLaws : Set (ProbabilityMeasure Ω)))
    rw [ProbabilityMeasure.toMeasure_map, lintegral_map heval hf, (hP A hA).2]
    apply lintegral_congr_ae
    filter_upwards [hfrow] with R hR
    exact congrArg (fun S : ProbabilityMeasure Ω => (S : Measure Ω) A) hR.symm
  -- Apply §2.3(v) on the trace space of zero-one laws.
  have htrace := zeroOne_representation_eq_pointProbability_law_provider P ν hbary
  let i : ↥(zeroOneLaws : Set (ProbabilityMeasure Ω)) →
      (Set.univ : Set (ProbabilityMeasure Ω)) := fun R => ⟨R.val, Set.mem_univ _⟩
  have hi : Measurable i := measurable_subtype_coe.subtype_mk
  have hback : Measure.map i (ν : Measure (zeroOneLaws : Set (ProbabilityMeasure Ω))) =
      (μ : Measure (Set.univ : Set (ProbabilityMeasure Ω))) := by
    change Measure.map i (μ.map f : Measure _) = _
    rw [ProbabilityMeasure.toMeasure_map, Measure.map_map hi hf]
    calc
      Measure.map (i ∘ f) (μ : Measure _) = Measure.map id (μ : Measure _) := by
        apply Measure.map_congr
        exact hfrow.mono fun R hR => Subtype.ext hR
      _ = _ := Measure.map_id
  -- Push the trace identity back to the full class to recover formula (2.3).
  rw [← hback, htrace, Measure.map_map hi
    (pointProbabilityToZeroOneLaws_law_isBarycentre_provider P).1]
  rfl

end ExtremeDecomposition

end
