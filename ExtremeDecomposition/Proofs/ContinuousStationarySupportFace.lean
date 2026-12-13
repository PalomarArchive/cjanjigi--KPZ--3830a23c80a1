module

public import ExtremeDecomposition.Proofs.ContinuousLawFromRationalSupport
public import ExtremeDecomposition.Frozen.Core.Barycentre.IsConvexMeasurableIsomorphism
import Mathlib.Dynamics.Ergodic.MeasurePreserving

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology ProbabilityTheory

namespace ExtremeDecomposition

/-- The Q2 continuous-path consequence of Dynkin §§9.2 and 12.2: forgetting
continuity identifies stationary continuous-path laws with the raw laws carried
by continuous rational skeletons, preserving measurable arbitrary barycentres. -/
theorem exists_continuous_rationalSupportFace_isomorphism {E : Type*}
    [TopologicalSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
    (p : ℝ≥0 → MarkovKernel E) (hp : IsMeasurableMarkovSemigroup p) :
    let F := {P ∈ realTimeStationaryMarkovLaws p |
      (P.map rationalSkeleton : Measure (ProcessPath (fun _ : ℚ => E)))
        (Set.range (continuousPathSkeleton (E := E))) = 1}
    ∃ T : continuousStationaryMarkovLaws p ≃ F,
      IsConvexMeasurableIsomorphism (continuousStationaryMarkovLaws p) F T ∧
      ∀ P : continuousStationaryMarkovLaws p,
        (T P).val = P.val.map continuousPathToProduct := by
  classical
  let F := {P ∈ realTimeStationaryMarkovLaws p |
    (P.map rationalSkeleton : Measure (ProcessPath (fun _ : ℚ => E)))
      (Set.range (continuousPathSkeleton (E := E))) = 1}
  have hi := continuousPathToProduct_measurable_provider (E := E)
  have hr := rationalSkeleton_measurable_provider (E := E)
  have he := continuousPathSkeleton_measurableEmbedding (E := E)
  have hcomp : rationalSkeleton ∘ continuousPathToProduct =
      continuousPathSkeleton (E := E) := rfl
  -- Rational coding makes the product pushforward injective on continuous laws.
  have hinj : Function.Injective
      (fun μ : Measure (ContinuousMarkovPath E) => μ.map continuousPathToProduct) := by
    intro μ ν h
    apply he.map_injective
    have hs := congrArg (Measure.map (rationalSkeleton (E := E))) h
    simpa only [Measure.map_map hr hi, hcomp] using hs
  -- The forward image is stationary and its rational marginal has full support.
  have hface (P : continuousStationaryMarkovLaws p) :
      P.val.map continuousPathToProduct ∈ F := by
    refine ⟨⟨P.property.1, ?_⟩, ?_⟩
    · intro t
      have hθ : Measurable (realTimeShift (E := E) t) :=
        Measurable.of_eval (fun s => measurable_pi_apply (s + t))
      exact MeasurePreserving.of_semiconj ⟨hi, rfl⟩ (P.property.2 t)
        (fun _ => rfl) hθ
    · change ((P.val : Measure (ContinuousMarkovPath E)).map continuousPathToProduct).map
        rationalSkeleton (range (continuousPathSkeleton (E := E))) = 1
      rw [Measure.map_map hr hi, hcomp, Measure.map_apply he.measurable he.measurableSet_range]
      simp only [Set.preimage_range, measure_univ]
  let f : continuousStationaryMarkovLaws p → F :=
    fun P => ⟨P.val.map continuousPathToProduct, hface P⟩
  have hf : Measurable f := by
    apply Measurable.subtype_mk
    apply Measurable.subtype_mk
    exact (Measure.measurable_map _ hi).comp
      (measurable_subtype_coe.comp measurable_subtype_coe)
  have hbij : Function.Bijective f := by
    constructor
    · intro P Q h
      apply Subtype.ext
      apply Subtype.ext
      apply hinj
      exact congrArg (fun R : F => (R.val : Measure (ProcessPath (fun _ : ℝ => E)))) h
    · intro P
      obtain ⟨Q, hQ⟩ := exists_continuousLaw_of_rational_support p hp
        ⟨P.val, P.property.1⟩ P.property.2
      exact ⟨Q, Subtype.ext hQ⟩
  let T : continuousStationaryMarkovLaws p ≃ F := Equiv.ofBijective f hbij
  have hfT : Measurable (T : continuousStationaryMarkovLaws p → F) := hf
  have hT (P : continuousStationaryMarkovLaws p) :
      (T P).val = P.val.map continuousPathToProduct := rfl
  -- The inverse is comap of the rational marginal along the Borel embedding.
  have hcomap (P : F) :
      ((T.symm P).val : Measure (ContinuousMarkovPath E)) =
        (P.val.map rationalSkeleton : Measure (ProcessPath (fun _ : ℚ => E))).comap
          continuousPathSkeleton := by
    have hraw := hT (T.symm P)
    rw [T.apply_symm_apply] at hraw
    rw [hraw, ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
      Measure.map_map hr hi, hcomp, he.comap_map]
  have hinverse_eval (P : F) (A : Set (ContinuousMarkovPath E))
      (hA : MeasurableSet A) :
      ((T.symm P).val : Measure _) A =
        (P.val : Measure _) (rationalSkeleton ⁻¹' (continuousPathSkeleton '' A)) := by
    rw [hcomap P, he.comap_apply, ProbabilityMeasure.toMeasure_map,
      Measure.map_apply hr (he.measurableSet_image.mpr hA)]
  have hTi : Measurable T.symm := by
    apply Measurable.subtype_mk
    apply Measurable.subtype_mk
    apply Measure.measurable_of_measurable_coe
    intro A hA
    change Measurable (fun P : F => ((T.symm P).val : Measure (ContinuousMarkovPath E)) A)
    simp_rw [hinverse_eval _ A hA]
    exact (Measure.measurable_coe (hr (he.measurableSet_image.mpr hA))).comp
      (measurable_subtype_coe.comp measurable_subtype_coe)
  -- Pushforward preserves the eventwise barycentre identity.
  have hforward : PreservesConvexStructure (continuousStationaryMarkovLaws p) F T := by
    refine ⟨hfT, ?_⟩
    intro μ P hμ A hA
    have hmeas : Measurable (fun R : F => (R.val : Measure _) A) :=
      (Measure.measurable_coe hA).comp
        (measurable_subtype_coe.comp measurable_subtype_coe)
    refine ⟨hmeas, ?_⟩
    rw [ProbabilityMeasure.toMeasure_map, lintegral_map hmeas hfT]
    simp_rw [hT, ProbabilityMeasure.toMeasure_map, Measure.map_apply hi hA]
    exact (hμ (continuousPathToProduct ⁻¹' A) (hi hA)).2
  -- Borel images express every inverse evaluation as a raw evaluation.
  have hbackward : PreservesConvexStructure F (continuousStationaryMarkovLaws p)
      T.symm := by
    refine ⟨hTi, ?_⟩
    intro μ P hμ A hA
    have hmeas : Measurable
        (fun R : continuousStationaryMarkovLaws p => (R.val : Measure _) A) :=
      (Measure.measurable_coe hA).comp
        (measurable_subtype_coe.comp measurable_subtype_coe)
    refine ⟨hmeas, ?_⟩
    rw [ProbabilityMeasure.toMeasure_map, lintegral_map hmeas hTi]
    simp_rw [hinverse_eval _ A hA]
    exact (hμ (rationalSkeleton ⁻¹' (continuousPathSkeleton '' A))
      (hr (he.measurableSet_image.mpr hA))).2
  exact ⟨T, ⟨hforward, hbackward⟩, hT⟩

end ExtremeDecomposition

end
