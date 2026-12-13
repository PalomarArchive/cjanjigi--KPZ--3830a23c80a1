module

public import ExtremeDecomposition.Frozen.Core.Barycentre.IsSimplex
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace ExtremeDecomposition

private theorem measurable_evaluation {Ω : Type*} [MeasurableSpace Ω]
    (M : Set (ProbabilityMeasure Ω)) {A : Set Ω} (hA : MeasurableSet A) :
    Measurable (fun R : M => (R.val : Measure Ω) A) :=
  (Measure.measurable_coe hA).comp (measurable_subtype_coe.comp measurable_subtype_coe)

private theorem barycentre_inclusion {Ω : Type*} [MeasurableSpace Ω]
    {F M : Set (ProbabilityMeasure Ω)} (hFM : F ⊆ M)
    (μ : ProbabilityMeasure F) (P : ProbabilityMeasure Ω) :
    IsBarycentre M (μ.map (inclusion hFM)) P ↔ IsBarycentre F μ P := by
  constructor <;> intro h A hA
  · refine ⟨measurable_evaluation F hA, ?_⟩
    have h := (h A hA).2
    rw [ProbabilityMeasure.toMeasure_map,
      lintegral_map (measurable_evaluation M hA) (measurable_inclusion hFM)] at h
    exact h
  · refine ⟨measurable_evaluation M hA, ?_⟩
    rw [ProbabilityMeasure.toMeasure_map,
      lintegral_map (measurable_evaluation M hA) (measurable_inclusion hFM)]
    exact (h A hA).2

private theorem exists_law_on_range {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (f : A → B) (hf : MeasurableEmbedding f) (μ : ProbabilityMeasure B)
    (hμ : ∀ᵐ x ∂(μ : Measure B), x ∈ range f) :
    ∃ ν : ProbabilityMeasure A, ν.map f = μ := by
  let : IsProbabilityMeasure ((μ : Measure B).comap f) :=
    hf.isProbabilityMeasure_comap hμ
  refine ⟨⟨(μ : Measure B).comap f, inferInstance⟩, ?_⟩
  apply Subtype.ext
  exact (hf.map_comap _).trans (Measure.restrict_eq_self_of_ae_mem hμ)

private theorem face_support {Ω : Type*} [MeasurableSpace Ω]
    (M : Set (ProbabilityMeasure Ω)) {D : Set Ω} (hD : MeasurableSet D)
    (μ : ProbabilityMeasure M) (P : ProbabilityMeasure Ω)
    (hP : (P : Measure Ω) D = 1) (hb : IsBarycentre M μ P) :
    ∀ᵐ R ∂(μ : Measure M), (R.val : Measure Ω) D = 1 := by
  -- The barycentre at D is maximal, so its bounded evaluations equal one almost surely.
  have hint : (∫⁻ R : M, (R.val : Measure Ω) D ∂(μ : Measure M)) = 1 :=
    (hb D hD).2.symm.trans hP
  apply ae_eq_of_ae_le_of_lintegral_le
      (Filter.Eventually.of_forall (fun R : M => prob_le_one))
      (hint ▸ ENNReal.one_ne_top) measurable_const.aemeasurable
  simp only [lintegral_const, measure_univ, mul_one, hint, le_refl]

/-- Dynkin §2.2 and Q2: imposing probability one on a measurable event preserves
extreme points and the simplex property. -/
theorem probabilityOne_face_extreme_simplex {Ω : Type*} [MeasurableSpace Ω]
    (M : Set (ProbabilityMeasure Ω)) (D : Set Ω) (hD : MeasurableSet D) :
    let F := {P ∈ M | (P : Measure Ω) D = 1}
    (∀ P ∈ F, IsExtremePoint F P ↔ IsExtremePoint M P) ∧
      (IsSimplex M → IsSimplex F) := by
  let F := {P ∈ M | (P : Measure Ω) D = 1}
  have hFM : F ⊆ M := fun _ h => h.1
  let i : F → M := inclusion hFM
  have hi_meas : Measurable i := measurable_inclusion hFM
  have htrace : MeasurableSet (Subtype.val ⁻¹' F : Set M) := by
    have h := (measurable_evaluation M hD) (measurableSet_singleton 1)
    convert h using 1
    ext R
    simp only [mem_preimage, mem_ofPred_eq, mem_singleton_iff, F, R.property, true_and]
  have hi : MeasurableEmbedding i :=
    ⟨inclusion_injective hFM, hi_meas, fun _ hs => htrace.image_inclusion' hFM hs⟩
  have hrange : range i = {R : M | (R.val : Measure Ω) D = 1} := by
    ext R
    constructor
    · rintro ⟨S, rfl⟩
      exact S.property.2
    · intro h
      exact ⟨⟨R.val, R.property, h⟩, rfl⟩
  have hlift (μ : ProbabilityMeasure M) (P : F) (hb : IsBarycentre M μ P.val) :
      ∃ ν : ProbabilityMeasure F, ν.map i = μ := by
    apply exists_law_on_range i hi μ
    rw [hrange]
    exact face_support M hD μ P.val P.property.2 hb
  -- Restrict a representing law to the face, or push it into M.
  have hext : ∀ P ∈ F, IsExtremePoint F P ↔ IsExtremePoint M P := by
    intro P hP
    constructor
    · rintro ⟨_, he⟩
      refine ⟨hP.1, ?_⟩
      intro μ hb
      obtain ⟨ν, hν⟩ := hlift μ ⟨P, hP⟩ hb
      have hbν : IsBarycentre F ν P :=
        (barycentre_inclusion hFM ν P).mp (hν ▸ hb)
      have hd := congrArg (Measure.map i) (he ν hbν)
      rw [← ProbabilityMeasure.toMeasure_map, hν, Measure.map_dirac' hi_meas] at hd
      exact hd
    · rintro ⟨_, he⟩
      refine ⟨hP, ?_⟩
      intro ν hb
      apply hi.map_injective
      rw [← ProbabilityMeasure.toMeasure_map, Measure.map_dirac' hi_meas]
      exact he _ ((barycentre_inclusion hFM ν P).mpr hb)
  refine ⟨hext, ?_⟩
  intro hM
  -- Every mixture of face laws stays in the face.
  have hconvex : IsConvexClass F := by
    intro ν
    obtain ⟨P, hb⟩ := hM.1 (ν.map i)
    have hbF := (barycentre_inclusion hFM ν P.val).mp hb
    have hPD : (P.val : Measure Ω) D = 1 := by
      rw [(hbF D hD).2]
      simp only [show (fun R : F => (R.val : Measure Ω) D) = (fun _ => 1) from
        funext (fun R => R.property.2), lintegral_const, measure_univ, mul_one]
    exact ⟨⟨P.val, P.property, hPD⟩, hbF⟩
  -- The extreme trace of the face is the inclusion preimage of the old trace.
  have hetrace : MeasurableSet {P : F | P.val ∈ extremePoints F} := by
    have h := hM.2.1.preimage hi_meas
    convert h using 1
    ext P
    exact hext P.val P.property
  refine ⟨hconvex, hetrace, ?_⟩
  intro P
  obtain ⟨μ, hμ, hunique⟩ := hM.2.2 (i P)
  obtain ⟨ν, hν⟩ := hlift μ P hμ.1
  have hbν : IsBarycentre F ν P.val :=
    (barycentre_inclusion hFM ν P.val).mp (hν ▸ hμ.1)
  -- Concentration transports along the measurable inclusion.
  have hcν : IsConcentratedOn ν {R : F | R.val ∈ extremePoints F} := by
    have hc : ∀ᵐ R ∂(ν.map i : Measure M), R.val ∈ extremePoints M := hν ▸ hμ.2
    rw [ProbabilityMeasure.toMeasure_map] at hc
    exact (hi.ae_map_iff.mp hc).mono (fun R hR => (hext R.val R.property).mpr hR)
  refine ⟨ν, ⟨hbν, hcν⟩, ?_⟩
  intro ξ hξ
  -- Uniqueness follows after pushing both representations into M.
  have hcξ : IsConcentratedOn (ξ.map i) {R : M | R.val ∈ extremePoints M} := by
    rw [IsConcentratedOn, ProbabilityMeasure.toMeasure_map]
    exact hi.ae_map_iff.mpr (hξ.2.mono (fun R hR => (hext R.val R.property).mp hR))
  have heq : ξ.map i = μ :=
    hunique _ ⟨(barycentre_inclusion hFM ξ P.val).mpr hξ.1, hcξ⟩
  apply Subtype.ext
  apply hi.map_injective
  exact
    congrArg (fun ρ : ProbabilityMeasure M => (ρ : Measure M)) (heq.trans hν.symm)

end ExtremeDecomposition

end
