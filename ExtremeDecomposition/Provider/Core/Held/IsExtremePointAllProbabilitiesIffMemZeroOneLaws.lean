module

public import ExtremeDecomposition.Frozen.Core.Barycentre.IsExtremePoint
public import ExtremeDecomposition.Frozen.Core.Held.ZeroOneLaws
import ExtremeDecomposition.Proofs.BinaryBarycentricExtremality
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace ExtremeDecomposition

/-- Dynkin §2.3(ii), (iv), with the approved zero-one formulation: a probability
is extreme among all probabilities exactly when every measurable event has mass
zero or one. -/
theorem isExtremePoint_all_probabilities_iff_mem_zeroOneLaws_provider {Ω : Type*}
    [MeasurableSpace Ω] (P : ProbabilityMeasure Ω) :
    IsExtremePoint Set.univ P ↔ P ∈ zeroOneLaws := by
  classical
  constructor
  · intro hP
    refine ⟨le_rfl, ?_⟩
    intro A hA
    by_contra hnot
    have hzero : (P : Measure Ω) A ≠ 0 := fun h => hnot (Or.inl h)
    have hone : (P : Measure Ω) A ≠ 1 := fun h => hnot (Or.inr h)
    have hcompl : (P : Measure Ω) Aᶜ ≠ 0 := by
      intro h
      apply hone
      have hadd := measure_add_measure_compl (μ := (P : Measure Ω)) hA
      simpa [h] using hadd
    -- Split at the nontrivial event and normalize both restricted laws.
    have hprob (B : Set Ω) (hB : (P : Measure Ω) B ≠ 0) :
        IsProbabilityMeasure (((P : Measure Ω) B)⁻¹ • (P : Measure Ω).restrict B) := by
      constructor
      rw [Measure.smul_apply, Measure.restrict_apply MeasurableSet.univ,
        Set.univ_inter, smul_eq_mul]
      exact ENNReal.inv_mul_cancel hB (measure_ne_top _ _)
    let R : ProbabilityMeasure Ω := ⟨_, hprob A hzero⟩
    let S : ProbabilityMeasure Ω := ⟨_, hprob Aᶜ hcompl⟩
    have hR : (P : Measure Ω) A • (R : Measure Ω) = (P : Measure Ω).restrict A := by
      change _ • (_ • _) = _
      rw [smul_smul, ENNReal.mul_inv_cancel hzero (measure_ne_top _ _), one_smul]
    have hS : (P : Measure Ω) Aᶜ • (S : Measure Ω) = (P : Measure Ω).restrict Aᶜ := by
      change _ • (_ • _) = _
      rw [smul_smul, ENNReal.mul_inv_cancel hcompl (measure_ne_top _ _), one_smul]
    -- Use the public barycentric-to-binary implication without countability.
    have hext := isExtremePoint_binary_of_isExtremePoint Set.univ P hP
    have hRP : (R : Measure Ω) = (P : Measure Ω) :=
      hext.2 ⟨R, Set.mem_univ _, rfl⟩ ⟨S, Set.mem_univ _, rfl⟩
        ⟨(P : Measure Ω) A, (P : Measure Ω) Aᶜ, pos_iff_ne_zero.2 hzero,
          pos_iff_ne_zero.2 hcompl,
          by simpa using measure_add_measure_compl (μ := (P : Measure Ω)) hA,
          by rw [hR, hS, Measure.restrict_add_restrict_compl hA]⟩
    have hRA : (R : Measure Ω) A = 1 := by
      change (((P : Measure Ω) A)⁻¹ • (P : Measure Ω).restrict A) A = 1
      rw [Measure.smul_apply, Measure.restrict_apply hA, Set.inter_self, smul_eq_mul]
      exact ENNReal.inv_mul_cancel hzero (measure_ne_top _ _)
    exact hone (hRP ▸ hRA)
  · intro hP
    refine ⟨Set.mem_univ _, ?_⟩
    intro μ hμ
    let p : (Set.univ : Set (ProbabilityMeasure Ω)) := ⟨P, Set.mem_univ _⟩
    -- Zero and one barycentric evaluations force agreement almost surely.
    have heval (A : Set Ω) (hA : MeasurableSet A) :
        ∀ᵐ R ∂(μ : Measure (Set.univ : Set (ProbabilityMeasure Ω))),
          (R.val : Measure Ω) A = (p.val : Measure Ω) A := by
      rcases hP.2 A hA with hz | ho
      · have hint := (hμ A hA).2.symm.trans hz
        filter_upwards [(lintegral_eq_zero_iff (hμ A hA).1).1 hint] with R hR
        exact hR.trans hz.symm
      · have hint := (hμ A hA).2.symm.trans ho
        have hle : (fun R : (Set.univ : Set (ProbabilityMeasure Ω)) =>
            (R.val : Measure Ω) A) ≤ᵐ[(μ : Measure _)] (fun _ => 1) :=
          Filter.Eventually.of_forall fun R => prob_le_one
        have heq := ae_eq_of_ae_le_of_lintegral_le hle
          (by rw [hint]; exact ENNReal.one_ne_top)
          measurable_const.aemeasurable (by simp [hint])
        exact heq.mono fun R hR => hR.trans ho.symm
    -- Agreement is stable under finite intersections. Close the evaluation
    -- generators under complements and countable unions to implement Giry
    -- uniqueness directly, without choosing a countable determining family.
    let mOrig : MeasurableSpace (Set.univ : Set (ProbabilityMeasure Ω)) := inferInstance
    let m : MeasurableSpace (Set.univ : Set (ProbabilityMeasure Ω)) :=
      { MeasurableSet' := fun s => ∀ᵐ R ∂(μ : Measure (Set.univ : Set (ProbabilityMeasure Ω))),
          (R ∈ s ↔ p ∈ s)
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
    -- Every measurable Giry event consequently has its Dirac mass.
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
