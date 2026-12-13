module

public import HermiteSobolev.Symmetry.Invariance
public import HermiteSobolev.Space.Inclusion
public import HermiteSobolev.Frozen.Gaussian.CanonicalMeasure
public import HermiteSobolev.Frozen.Gaussian.IsWhiteNoise
public import HermiteSobolev.Frozen.Symmetry.DualSymmetry
public import HermiteSobolev.Frozen.ProbabilitySpace.SymmetryGroup
public import HermiteSobolev.Frozen.ProbabilitySpace.CompletedMeasure
public import Mathlib.Topology.DenseEmbedding
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-!
The fixed-test white-noise covariance identities of `S9`, `sec:WNsetting`.
The evaluation identity extends from the dense test space by the covariance
isometry in scalar L². Each fixed map and test has its own almost-sure identity.
-/

@[expose] public noncomputable section

namespace HermiteSobolev

open MeasureTheory

private theorem noise_inner {P : Measure HDual} {W : L2 → HDual → ℝ}
    (hW : IsWhiteNoise P W) (f g : L2) :
    inner ℝ (((hW.2.1.hasGaussianLaw_eval f).memLp_two).toLp (W f))
      (((hW.2.1.hasGaussianLaw_eval g).memLp_two).toLp (W g)) = inner ℝ f g := by
  rw [MeasureTheory.L2.inner_def]
  calc
    _ = ∫ φ, W f φ * W g φ ∂P := by
      apply integral_congr_ae
      filter_upwards [((hW.2.1.hasGaussianLaw_eval f).memLp_two).coeFn_toLp,
        ((hW.2.1.hasGaussianLaw_eval g).memLp_two).coeFn_toLp] with φ hf hg
      simp only [Real.inner_apply, hf, hg]
    _ = _ := (hW.2.2.2.2 f g).2

private theorem noise_isometry {P : Measure HDual} {W : L2 → HDual → ℝ}
    (hW : IsWhiteNoise P W) :
    Isometry (fun f => ((hW.2.1.hasGaussianLaw_eval f).memLp_two).toLp (W f)) := by
  let N : L2 → Lp ℝ 2 P := fun f => ((hW.2.1.hasGaussianLaw_eval f).memLp_two).toLp (W f)
  change Isometry N
  apply isometry_iff_dist_eq.mpr
  intro f g
  have hnorm (v : L2) : ‖N v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, noise_inner hW, real_inner_self_eq_norm_sq]
  have hs : ‖N f - N g‖ ^ 2 = ‖f - g‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_sub_sq_real, hnorm, hnorm, noise_inner hW]
  simp only [dist_eq_norm]
  nlinarith only [hs, norm_nonneg (N f - N g), norm_nonneg (f - g)]

/-- The fixed-map, fixed-test white-noise identity (`S9`, `sec:WNsetting`). -/
theorem white_noise_symmetry
    (ι : Inclusion) (U : L2Actions) (R : TestActions ι U)
    (μ : CanonicalMeasure ι) (W : L2 → HDual → ℝ)
    (hW : IsWhiteNoise μ.val W)
    (hW_evaluation : ∀ (f : H) (φ : HDual), W (ι.val f) φ = evaluation f φ)
    (G : Symmetry → HDual ≃L[ℝ] HDual)
    (hG : ∀ q, (G q).toContinuousLinearMap = dualSymmetry R q) :
    ∀ (q : Symmetry) (f : L2), ∀ᵐ φ ∂μ.val,
      W f (G q φ) = W (U.val (inverseSymmetry q) f) φ := by
  intro q f
  -- S7 makes pullback an isometry of scalar L².
  have hmp : MeasurePreserving (G q) μ.val μ.val :=
    generated_dual_group_measurePreserving ι U R μ G hG _ (Subgroup.subset_closure ⟨q, rfl⟩)
  -- Gaussian evaluations belong to scalar L² with the given representatives.
  have hmemLp (v : L2) : MemLp (W v) 2 μ.val :=
    (hW.2.1.hasGaussianLaw_eval v).memLp_two
  let N : L2 → Lp ℝ 2 μ.val := fun v => (hmemLp v).toLp (W v)
  let A : L2 → Lp ℝ 2 μ.val := fun v => Lp.compMeasurePreserving (G q) hmp (N v)
  let B : L2 → Lp ℝ 2 μ.val := fun v => N (U.val (inverseSymmetry q) v)
  have hA : Continuous A :=
    (Lp.isometry_compMeasurePreserving hmp).continuous.comp (noise_isometry hW).continuous
  have hB : Continuous B :=
    (noise_isometry hW).continuous.comp (U.val (inverseSymmetry q)).continuous
  -- On tests, dual pullback and the test-action intertwining give exact equality.
  have htest (h : H) (φ : HDual) :
      W (ι.val h) (G q φ) = W (U.val (inverseSymmetry q) (ι.val h)) φ := by
    rw [hW_evaluation, ← R.property (inverseSymmetry q) h, hW_evaluation]
    change (G q φ) h = φ (R.val (inverseSymmetry q) h)
    have he := congrArg (fun T : HDual →L[ℝ] HDual => T φ h) (hG q)
    exact he
  -- Extend equality of the two continuous L² maps along the dense inclusion.
  have hAB : A = B := (Inclusion.continuous_injective_denseRange ι).2.2.equalizer hA hB (by
    funext h
    apply Lp.ext
    have hc := hmp.quasiMeasurePreserving.ae_eq_comp (hmemLp (ι.val h)).coeFn_toLp
    filter_upwards [Lp.coeFn_compMeasurePreserving (N (ι.val h)) hmp, hc,
      (hmemLp (U.val (inverseSymmetry q) (ι.val h))).coeFn_toLp]
      with φ ha hn hb
    exact ha.trans (hn.trans ((htest h φ).trans hb.symm)))
  have hc := hmp.quasiMeasurePreserving.ae_eq_comp (hmemLp f).coeFn_toLp
  have heq : A f =ᵐ[μ.val] B f := by rw [hAB]
  filter_upwards [heq, Lp.coeFn_compMeasurePreserving (N f) hmp, hc,
    (hmemLp (U.val (inverseSymmetry q) f)).coeFn_toLp]
    with φ he ha hn hb
  exact hn.symm.trans (ha.symm.trans (he.trans hb))

/-- The same fixed-map, fixed-test identity on the completion (`S9`, `sec:WNsetting`). -/
theorem white_noise_symmetry_completion
    (ι : Inclusion) (U : L2Actions) (R : TestActions ι U)
    (μ : CanonicalMeasure ι) (W : L2 → HDual → ℝ)
    (hW : IsWhiteNoise μ.val W)
    (hW_evaluation : ∀ (f : H) (φ : HDual), W (ι.val f) φ = evaluation f φ)
    (G : Symmetry → HDual ≃L[ℝ] HDual)
    (hG : ∀ q, (G q).toContinuousLinearMap = dualSymmetry R q) :
    letI : MeasurableSpace HDual := completedSigma μ.val
    ∀ (q : Symmetry) (f : L2), ∀ᵐ φ ∂(completedMeasure μ.val),
      W f (G q φ) = W (U.val (inverseSymmetry q) f) φ := by
  -- Completion has the same a.e. filter, with the same white-noise representatives.
  exact white_noise_symmetry ι U R μ W hW hW_evaluation G hG

end HermiteSobolev
