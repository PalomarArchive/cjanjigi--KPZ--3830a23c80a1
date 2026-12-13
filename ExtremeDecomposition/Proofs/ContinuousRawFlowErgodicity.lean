module

public import ExtremeDecomposition.Proofs.ContinuousRationalEmbedding
public import ExtremeDecomposition.Provider.RealTime.RegularPathMarkov.ContinuousPathToProductMeasurable
public import ExtremeDecomposition.Provider.RealTime.RealTimeMarkov.RationalSkeletonMeasurable
public import ExtremeDecomposition.Frozen.RealTime.RegularPathMarkov.ContinuousPathShift
public import ExtremeDecomposition.Frozen.RealTime.RealTimeMarkov.RealTimeShift
public import ExtremeDecomposition.Frozen.RealTime.RealTimeMarkov.IsErgodicRealFlow
public import Mathlib.Dynamics.Ergodic.MeasurePreserving

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter

namespace ExtremeDecomposition

/-- Ergodicity is unchanged by forgetting continuity of paths. This is the Q2
continuous-path transport for Dynkin §§9.2 and 12.1. -/
theorem continuousFlow_ergodic_iff_raw {E : Type*} [TopologicalSpace E]
    [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
    (P : ProbabilityMeasure (ContinuousMarkovPath E)) :
    IsErgodicRealFlow continuousPathShift P ↔
      IsErgodicRealFlow realTimeShift (P.map continuousPathToProduct) := by
  have hi := continuousPathToProduct_measurable_provider (E := E)
  have he := continuousPathSkeleton_measurableEmbedding (E := E)
  have hr := rationalSkeleton_measurable_provider (E := E)
  -- Forgetting continuity intertwines every shift, and both shifts are measurable.
  have hinter (t : ℝ) : realTimeShift t ∘ continuousPathToProduct =
      continuousPathToProduct ∘ continuousPathShift (E := E) t := rfl
  have hraw (t : ℝ) : Measurable (realTimeShift (E := E) t) :=
    measurable_pi_iff.mpr fun s => measurable_pi_apply (s + t)
  have hcont (t : ℝ) : Measurable (continuousPathShift (E := E) t) := by
    apply he.measurable_comp_iff.mp
    exact measurable_pi_iff.mpr fun q => ContinuousMap.measurable_eval ((q : ℝ) + t)
  -- The Borel rational image represents every continuous event on the raw product.
  have hlift (A : Set (ContinuousMarkovPath E)) (hA : MeasurableSet A) :
      ∃ B : Set (ℝ → E), MeasurableSet B ∧ continuousPathToProduct ⁻¹' B = A := by
    refine ⟨rationalSkeleton ⁻¹' (continuousPathSkeleton '' A),
      hr (he.measurableSet_image.mpr hA), ?_⟩
    exact he.injective.preimage_image A
  have hmass (B : Set (ℝ → E)) (hB : MeasurableSet B) :
      (P.map continuousPathToProduct : Measure (ℝ → E)) B =
        (P : Measure _) (continuousPathToProduct ⁻¹' B) :=
    Measure.map_apply hi hB
  constructor
  · intro hP
    constructor
    · intro t
      refine ⟨hraw t, ?_⟩
      change ((P : Measure (ContinuousMarkovPath E)).map continuousPathToProduct).map (realTimeShift t) = _
      rw [Measure.map_map (hraw t) hi, hinter t,
        ← Measure.map_map hi (hcont t), (hP.1 t).map_eq]
      rfl
    · intro B hB hBinv
      -- Pull raw invariant events back along the equivariant inclusion.
      have hinv (t : ℝ) : ∀ᵐ ω ∂(P : Measure _),
          ω ∈ continuousPathToProduct ⁻¹' B ↔
            continuousPathShift t ω ∈ continuousPathToProduct ⁻¹' B :=
        ae_of_ae_map hi.aemeasurable (hBinv t)
      rw [hmass B hB]
      exact hP.2 _ (hi hB) hinv
  · intro hP
    constructor
    · intro t
      refine ⟨hcont t, ?_⟩
      -- Test shift preservation on the raw representatives of continuous events.
      apply Measure.ext
      intro A hA
      obtain ⟨B, hB, hBA⟩ := hlift A hA
      rw [Measure.map_apply (hcont t) hA, ← hBA]
      have hpre : continuousPathShift t ⁻¹' (continuousPathToProduct ⁻¹' B) =
          continuousPathToProduct ⁻¹' (realTimeShift t ⁻¹' B) := rfl
      rw [hpre, ← hmass _ ((hraw t) hB), ← hmass B hB]
      exact (hP.1 t).measure_preimage hB.nullMeasurableSet
    · intro A hA hAinv
      obtain ⟨B, hB, hBA⟩ := hlift A hA
      -- Push the invariant-event identity forward using measurability of its predicate.
      have hinv (t : ℝ) : ∀ᵐ ω ∂(P.map continuousPathToProduct : Measure (ℝ → E)),
          ω ∈ B ↔ realTimeShift t ω ∈ B := by
        apply (ae_map_iff hi.aemeasurable
          (hB.iff ((hraw t) hB))).mpr
        have hmem (ω : ContinuousMarkovPath E) : continuousPathToProduct ω ∈ B ↔ ω ∈ A :=
          Set.ext_iff.mp hBA ω
        filter_upwards [hAinv t] with ω hω
        exact (hmem ω).trans (hω.trans (hmem (continuousPathShift t ω)).symm)
      have hzero_one := hP.2 B hB hinv
      rwa [hmass B hB, hBA] at hzero_one

end ExtremeDecomposition

end
