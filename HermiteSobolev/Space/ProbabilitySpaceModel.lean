module

public import HermiteSobolev.Symmetry.TestActions
public import HermiteSobolev.Gaussian.WhiteNoiseExtension
public import HermiteSobolev.Symmetry.DualActions
public import HermiteSobolev.Symmetry.Invariance
public import HermiteSobolev.Symmetry.NoiseCovariance
public import HermiteSobolev.Gaussian.NoiseSigma
public import HermiteSobolev.Mixing.Generators

public import HermiteSobolev.Space.Inclusion
public import HermiteSobolev.Symmetry.L2Actions
public import HermiteSobolev.Gaussian.CanonicalLaw
public import HermiteSobolev.Frozen.Gaussian.CanonicalMeasure
public import HermiteSobolev.Space.DualBorel
public import HermiteSobolev.Frozen.Symmetry.TestActions
public import HermiteSobolev.Frozen.Symmetry.DualSymmetry
public import HermiteSobolev.Frozen.ProbabilitySpace.CompletedMeasure
public import HermiteSobolev.Frozen.ProbabilitySpace.SatisfiesProbabilitySpaceHypotheses

/-! # A common completed probability-space model

Assemble the inclusion, actions, Gaussian law and white noise on one
Hermite–Sobolev dual (`sec:WNsetting`, `S7`, `S9`, `prop:mixing`).
Completion preserves the white-noise laws, and equality of the noise and
completed sigma-algebras supplies the hypotheses of `sec:prob-space`.
-/

@[expose] public section

noncomputable section

namespace HermiteSobolev

open MeasureTheory

private theorem white_noise_completed (μ : Measure HDual) (W : L2 → HDual → ℝ)
    (hW : IsWhiteNoise μ W) :
    letI : MeasurableSpace HDual := completedSigma μ
    IsWhiteNoise (completedMeasure μ) W := by
  -- The completion restricts to the original Borel law.
  have hle : instMeasurableSpaceHDual ≤ completedSigma μ :=
    fun _ hs => hs.nullMeasurableSet
  have htrim : (completedMeasure μ).trim hle = μ := completion_trim μ
  have hmeas (f : L2) : @Measurable HDual ℝ (completedSigma μ) _ (W f) :=
    fun _ hs => (hW.1 f hs).nullMeasurableSet
  refine ⟨hmeas, ?_, ?_, ?_, ?_⟩
  · -- Every finite-dimensional pushforward is unchanged by completion.
    constructor
    intro S
    have hF : Measurable (fun φ => S.restrict (fun f => W f φ)) :=
      Measurable.of_eval fun f => hW.1 f
    have hFc : @Measurable HDual _ (completedSigma μ) _
        (fun φ => S.restrict (fun f => W f φ)) :=
      fun _ hs => (hF hs).nullMeasurableSet
    refine ⟨hFc.aemeasurable, ?_⟩
    have hmap : @Measure.map HDual _ (completedSigma μ) _
        (fun φ => S.restrict (fun f => W f φ)) (completedMeasure μ) =
        μ.map (fun φ => S.restrict (fun f => W f φ)) :=
      map_completion_of_measurable μ hF
    rw [hmap]
    exact (hW.2.1.hasGaussianLaw S).isGaussian_map
  · -- Borel integrands have the same integrability and means on the completion.
    intro f
    constructor
    · apply integrable_of_integrable_trim hle
      rw [htrim]
      exact (hW.2.2.1 f).1
    · rw [integral_trim hle (hW.1 f).stronglyMeasurable, htrim]
      exact (hW.2.2.1 f).2
  · -- Completion has exactly the same almost-everywhere filter.
    intro a b f g
    exact hW.2.2.2.1 a b f g
  · -- Transfer the integrable covariance products with their integral identities.
    intro f g
    constructor
    · apply integrable_of_integrable_trim hle
      rw [htrim]
      exact (hW.2.2.2.2 f g).1
    · rw [integral_trim hle (f := fun ω => W f ω * W g ω)
        ((hW.1 f).mul (hW.1 g)).stronglyMeasurable, htrim]
      exact (hW.2.2.2.2 f g).2

private theorem trimmed_model_clauses
    (m m₀ : MeasurableSpace HDual) (hm : m = m₀) (P : @Measure HDual m₀)
    (G : Symmetry → HDual ≃ₜ HDual)
    (hinv : ∀ g ∈ symmetryGroup G, @MeasurePreserving HDual HDual m₀ m₀ g P P)
    (hmix : (∀ s y : ℝ, (s, y) ≠ (0, 0) →
        @IsStronglyMixing HDual m₀ P (G (.shift s y))) ∧
      (∀ s a : ℝ, a ≠ 0 → @IsStronglyMixing HDual m₀ P (G (.shear s a)))) :
    ∃ hFW : m ≤ m₀,
      (∀ g ∈ symmetryGroup G,
        @MeasurePreserving HDual HDual m m g (P.trim hFW) (P.trim hFW)) ∧
      (∀ s y : ℝ, (s, y) ≠ (0, 0) →
        @IsStronglyMixing HDual m (P.trim hFW) (G (.shift s y))) ∧
      (∀ s a : ℝ, a ≠ 0 →
        @IsStronglyMixing HDual m (P.trim hFW) (G (.shear s a))) := by
  -- Equality of sigma-algebras makes trimming the identity operation.
  subst m
  refine ⟨le_rfl, ?_⟩
  rw [trim_eq_self]
  exact ⟨hinv, hmix⟩

/-- The common completed probability-space model of `sec:WNsetting`, with the
white-noise, symmetry, and mixing clauses (`S7`, `S9`, `prop:mixing`). -/
theorem ProbabilitySpace.exists_model :
    ∃ (ι : Inclusion) (U : L2Actions) (R : TestActions ι U)
      (μ : CanonicalMeasure ι) (W : L2 → HDual → ℝ)
      (G : Symmetry → HDual ≃L[ℝ] HDual),
      IsWhiteNoise μ.val W ∧
      (∀ (f : H) (φ : HDual), W (ι.val f) φ = evaluation f φ) ∧
      (∀ q, (G q).toContinuousLinearMap = dualSymmetry R q) ∧
      (∀ g ∈ symmetryGroup (fun q => (G q).toHomeomorph),
        MeasurePreserving g μ.val μ.val) ∧
      (letI : MeasurableSpace HDual := completedSigma μ.val
       let P := completedMeasure μ.val
       noiseSigma P W = completedSigma μ.val ∧
       SatisfiesProbabilitySpaceHypotheses P W U (fun q => (G q).toHomeomorph)) := by
  -- Choose each characterized object once, retaining the same witnesses throughout.
  obtain ⟨ι₀, hι, _⟩ := Inclusion.exists_unique
  let ι : Inclusion := ⟨ι₀, hι⟩
  obtain ⟨U₀, hU, _⟩ := L2Actions.exists_unique
  let U : L2Actions := ⟨U₀, hU⟩
  obtain ⟨R₀, hR, _⟩ := TestActions.exists_unique ι U
  let R : TestActions ι U := ⟨R₀, hR⟩
  obtain ⟨μ₀, hμ, _⟩ := CanonicalMeasure.exists_unique ι
  let μ : CanonicalMeasure ι := ⟨μ₀, hμ⟩
  obtain ⟨W, hW, hW_evaluation⟩ := CanonicalMeasure.exists_white_noise_extension ι μ
  obtain ⟨G, hG, _⟩ := TestActions.exists_unique_dualAutomorphisms ι U R
  -- Assemble Borel invariance and the white-noise identities for these witnesses.
  have hinv := generated_dual_group_measurePreserving ι U R μ G hG
  have hWc := white_noise_completed μ.val W hW
  have hnoise := noiseSigma_eq_completion ι μ W hW hW_evaluation
  have hinvc := generated_dual_group_measurePreserving_completion ι U R μ G hG
  have hS9 := white_noise_symmetry_completion ι U R μ W hW hW_evaluation G hG
  have hmix := canonical_generator_mixing ι U R μ G hG
  refine ⟨ι, U, R, μ, W, G, hW, hW_evaluation, hG, hinv, ?_⟩
  let : MeasurableSpace HDual := completedSigma μ.val
  let P := completedMeasure μ.val
  refine ⟨hnoise, HDual.polishSpace, ?_, ?_, ?_, hWc, hinvc, hS9, ?_⟩
  · -- The completed sigma-algebra contains every Borel event.
    intro s hs
    exact (show @MeasurableSet HDual instMeasurableSpaceHDual s from hs).nullMeasurableSet
  · -- The completion is complete and retains total mass one.
    change μ.val.completion.IsComplete
    infer_instance
  · exact ⟨μ.property.1.measure_univ⟩
  · -- The noise sigma-algebra is the completion, so its trim is exactly P.
    exact trimmed_model_clauses (noiseSigma P W) (completedSigma μ.val) hnoise P
      (fun q => (G q).toHomeomorph) hinvc hmix

/-- The completed probability-space model of `sec:WNsetting`. -/
theorem exists_probability_space_model_provider :
    ∃ (ι : Inclusion) (U : L2Actions) (R : TestActions ι U)
      (μ : CanonicalMeasure ι) (W : L2 → HDual → ℝ)
      (G : Symmetry → HDual ≃L[ℝ] HDual),
      IsWhiteNoise μ.val W ∧
      (∀ (f : H) (φ : HDual), W (ι.val f) φ = evaluation f φ) ∧
      (∀ q, (G q).toContinuousLinearMap = dualSymmetry R q) ∧
      (∀ g ∈ symmetryGroup (fun q => (G q).toHomeomorph),
        MeasurePreserving g μ.val μ.val) ∧
      (letI : MeasurableSpace HDual := completedSigma μ.val
       let P := completedMeasure μ.val
       noiseSigma P W = completedSigma μ.val ∧
       SatisfiesProbabilitySpaceHypotheses P W U (fun q => (G q).toHomeomorph)) := by
  exact ProbabilitySpace.exists_model

end HermiteSobolev

end

end
