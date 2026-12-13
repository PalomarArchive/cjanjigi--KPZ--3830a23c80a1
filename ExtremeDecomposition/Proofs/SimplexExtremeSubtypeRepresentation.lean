module

public import ExtremeDecomposition.Frozen.Core.Barycentre.IsSimplex
public import Mathlib.MeasureTheory.Integral.Lebesgue.Map

@[expose] public section

open MeasureTheory Set

namespace ExtremeDecomposition

/-- Dynkin §2.2 and Theorem 3.1: the unique extreme-supported law can be viewed
as a probability measure on the extreme subtype itself. -/
theorem simplex_extreme_subtype_representation {Ω : Type*} [MeasurableSpace Ω]
    (M : Set (ProbabilityMeasure Ω)) (hM : IsSimplex M) :
    MeasurableSet {P : M | P.val ∈ extremePoints M} ∧
      ∀ P : M, ∃! μ : ProbabilityMeasure (extremePoints M),
        IsBarycentre (extremePoints M) μ P.val := by
  classical
  let S : Set M := {P | P.val ∈ extremePoints M}
  let i : extremePoints M → M := fun R => ⟨R.val, R.property.1⟩
  -- Identify the extreme subtype with the measurable trace inside M.
  let e : extremePoints M ≃ᵐ S :=
    { toFun := fun R => ⟨i R, R.property⟩
      invFun := fun R => ⟨R.val.val, R.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      measurable_toFun := (measurable_subtype_coe.subtype_mk).subtype_mk
      measurable_invFun := (measurable_subtype_coe.comp measurable_subtype_coe).subtype_mk }
  have hi : MeasurableEmbedding i :=
    (MeasurableEmbedding.subtype_coe hM.2.1).comp e.measurableEmbedding
  have hrange : Set.range i = S := by
    ext R
    constructor
    · rintro ⟨Q, rfl⟩
      exact Q.property
    · intro hR
      exact ⟨⟨R.val, hR⟩, rfl⟩
  -- Pushing forward preserves every evaluation and hence the barycentre.
  have hpush (ν : ProbabilityMeasure (extremePoints M)) (P : M)
      (hν : IsBarycentre (extremePoints M) ν P.val) :
      IsBarycentre M (ν.map i) P.val := by
    intro A hA
    have hmeas : Measurable (fun R : M => (R.val : Measure Ω) A) :=
      (Measure.measurable_coe hA).comp
        (measurable_subtype_coe.comp measurable_subtype_coe)
    refine ⟨hmeas, ?_⟩
    rw [ProbabilityMeasure.toMeasure_map, lintegral_map hmeas hi.measurable]
    exact (hν A hA).2
  refine ⟨hM.2.1, ?_⟩
  intro P
  obtain ⟨μ, hμ, hunique⟩ := hM.2.2 P
  -- Restrict the concentrated law by comap; its total mass remains one.
  have hfull : ∀ᵐ R ∂(μ : Measure M), R ∈ Set.range i := by
    rw [hrange]
    exact hμ.2
  let ν : ProbabilityMeasure (extremePoints M) :=
    ⟨(μ : Measure M).comap i, hi.isProbabilityMeasure_comap hfull⟩
  have hmap : (ν.map i : Measure M) = μ := by
    rw [ProbabilityMeasure.toMeasure_map]
    exact (hi.map_comap _).trans (Measure.restrict_eq_self_of_ae_mem hfull)
  have hbary : IsBarycentre (extremePoints M) ν P.val := by
    intro A hA
    have h := hμ.1 A hA
    refine ⟨h.1.comp hi.measurable, ?_⟩
    rw [← hmap, ProbabilityMeasure.toMeasure_map,
      lintegral_map h.1 hi.measurable] at h
    exact h.2
  refine ⟨ν, hbary, ?_⟩
  intro ξ hξ
  -- Push a competing law into M, use uniqueness there, then injectivity.
  have hconc : IsConcentratedOn (ξ.map i) S := by
    apply hi.ae_map_iff.mpr
    exact Filter.Eventually.of_forall (fun R => R.property)
  have heq : ξ.map i = μ := hunique _ ⟨hpush ξ P hξ, hconc⟩
  apply Subtype.ext
  apply hi.map_injective
  exact (congrArg (fun ρ : ProbabilityMeasure M => (ρ : Measure M)) heq).trans hmap.symm

end ExtremeDecomposition

end
