module

public import ExtremeDecomposition.Frozen.Core.Barycentre.IsExtremePoint
public import ExtremeDecomposition.Frozen.Core.Barycentre.PointProbability
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace ExtremeDecomposition

/-- A point probability has only its Dirac representing law (Dynkin §2.3(ii)). -/
theorem pointProbability_isExtremePoint_provider {Ω : Type*} [MeasurableSpace Ω] (ω : Ω) :
    IsExtremePoint Set.univ (pointProbability ω) := by
  classical
  refine ⟨Set.mem_univ _, ?_⟩
  intro μ hμ
  let p : (Set.univ : Set (ProbabilityMeasure Ω)) := ⟨pointProbability ω, Set.mem_univ _⟩
  -- Each evaluation agrees almost surely with the zero or one value at the point.
  have heval (A : Set Ω) (hA : MeasurableSet A) :
      ∀ᵐ R ∂(μ : Measure (Set.univ : Set (ProbabilityMeasure Ω))),
        (R.val : Measure Ω) A = (p.val : Measure Ω) A := by
    by_cases hω : ω ∈ A
    · have hone : (p.val : Measure Ω) A = 1 := by
        simp [p, pointProbability, Measure.dirac_apply' _ hA, hω]
      have hint : (∫⁻ R : (Set.univ : Set (ProbabilityMeasure Ω)), (R.val : Measure Ω) A ∂(μ : Measure _)) = 1 :=
        (hμ A hA).2.symm.trans hone
      have hle : (fun R : (Set.univ : Set (ProbabilityMeasure Ω)) =>
          (R.val : Measure Ω) A) ≤ᵐ[(μ : Measure _)] (fun _ => 1) :=
        Filter.Eventually.of_forall fun R => prob_le_one
      have heq := ae_eq_of_ae_le_of_lintegral_le hle (by rw [hint]; exact ENNReal.one_ne_top)
        measurable_const.aemeasurable (by simp [hint])
      filter_upwards [heq] with R hR
      exact hR.trans hone.symm
    · have hzero : (p.val : Measure Ω) A = 0 := by
        simp [p, pointProbability, Measure.dirac_apply' _ hA, hω]
      have hint : (∫⁻ R : (Set.univ : Set (ProbabilityMeasure Ω)), (R.val : Measure Ω) A ∂(μ : Measure _)) = 0 :=
        (hμ A hA).2.symm.trans hzero
      filter_upwards [(lintegral_eq_zero_iff (hμ A hA).1).1 hint] with R hR
      exact hR.trans hzero.symm
  -- Close evaluation cylinders under complements and countable unions.
  let mOrig : MeasurableSpace (Set.univ : Set (ProbabilityMeasure Ω)) := inferInstance
  let m : MeasurableSpace (Set.univ : Set (ProbabilityMeasure Ω)) :=
    { MeasurableSet' := fun s => ∀ᵐ R ∂(μ : Measure (Set.univ : Set (ProbabilityMeasure Ω))), (R ∈ s ↔ p ∈ s)
      measurableSet_empty := Filter.Eventually.of_forall fun _ => Iff.rfl
      measurableSet_compl := fun _ hs => hs.mono fun _ h => not_congr h
      measurableSet_iUnion := fun s hs => (ae_all_iff.2 hs).mono fun R h => by
        simp only [mem_iUnion]
        exact exists_congr fun n => h n }
  let : MeasurableSpace (Set.univ : Set (ProbabilityMeasure Ω)) := mOrig
  have hgen : (inferInstance : MeasurableSpace (Set.univ : Set (ProbabilityMeasure Ω))) ≤ m := by
    change (((⨆ (A : Set Ω) (_ : MeasurableSet A),
      (borel ℝ≥0∞).comap (fun ν : Measure Ω => ν A)).comap
        (fun ν : ProbabilityMeasure Ω => (ν : Measure Ω))).comap Subtype.val) ≤ m
    simp only [MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
    refine iSup_le fun A => iSup_le fun hA => ?_
    rintro s ⟨t, _, rfl⟩
    exact (heval A hA).mono fun R h => by
      change (R.val : Measure Ω) A ∈ t ↔ (p.val : Measure Ω) A ∈ t
      rw [h]
  -- Hence every Giry event has the same mass as under the Dirac law.
  apply Measure.ext
  intro s hs
  have hs' := hgen s hs
  by_cases hp : p ∈ s
  · have heq : s =ᵐ[(μ : Measure _)] Set.univ := hs'.mono fun R h => by simp [h, hp]
    rw [measure_congr heq, measure_univ, Measure.dirac_apply' _ hs]
    simp [p, hp]
  · have heq : s =ᵐ[(μ : Measure _)] ∅ := hs'.mono fun R h => by simp [h, hp]
    rw [measure_congr heq, measure_empty, Measure.dirac_apply' _ hs]
    simp [p, hp]

end ExtremeDecomposition

end
