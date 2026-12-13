module

public import HermiteSobolev.Frozen.Gaussian.CanonicalMeasure
public import HermiteSobolev.Space.HilbertDual
public import HermiteSobolev.Space.DualBorel
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Moments.Variance

/-! # Canonical evaluation laws

The characteristic identity determines scalar evaluation laws and their Gaussian
finite marginals, as used in `sec:WNsetting`.
-/

@[expose] public section

noncomputable section
namespace HermiteSobolev
open MeasureTheory ProbabilityTheory

/-- Scalar evaluation has the centered Gaussian law (`sec:WNsetting`). -/
theorem CanonicalMeasure.map_evaluation (ι : Inclusion) (μ : CanonicalMeasure ι) (f : H) :
    μ.val.map (evaluation f) = gaussianReal 0 (NNReal.mk (‖ι.val f‖ ^ 2) (sq_nonneg _)) := by
  have : IsProbabilityMeasure μ.val := μ.property.1
  have hm := measurable_evaluation f
  have : IsProbabilityMeasure (gaussianReal 0 (NNReal.mk (‖ι.val f‖ ^ 2) (sq_nonneg _))) :=
    ProbabilityTheory.instIsProbabilityMeasureGaussianReal _ _
  -- Apply the characteristic identity to scalar multiples of the test.
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_apply_real, integral_map hm.aemeasurable (by fun_prop), charFun_gaussianReal]
  have h := (μ.property.2 (t • f)).2
  simp only [evaluation, map_smul, smul_eq_mul, Complex.ofReal_mul] at h
  rw [show (fun x : HDual => Complex.exp (↑t * ↑(evaluation f x) * Complex.I)) =
      (fun x => Complex.exp (Complex.I * (↑t * ↑(evaluation f x)))) by
        funext x; congr 1; ring]
  simp only [evaluation]
  rw [h]
  congr 1
  simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.ofReal_ofNat, NNReal.coe_mk, Complex.ofReal_zero, mul_zero, zero_mul, zero_sub]
  ring


/-- Canonical evaluations form a Gaussian process (`sec:WNsetting`). -/
theorem CanonicalMeasure.isGaussianProcess_evaluation (ι : Inclusion) (μ : CanonicalMeasure ι) :
    IsGaussianProcess evaluation μ.val := by
  -- Every dual functional is an evaluation, so the canonical law is Gaussian.
  have hg : IsGaussian μ.val := isGaussian_of_map_eq_gaussianReal fun L => by
    obtain ⟨f, hf⟩ := dual_functional_is_evaluation L
    refine ⟨0, NNReal.mk (‖ι.val f‖ ^ 2) (sq_nonneg _), ?_⟩
    have he : (L : HDual → ℝ) = evaluation f := funext hf
    rw [he]
    exact CanonicalMeasure.map_evaluation ι μ f
  -- Finite evaluation vectors are continuous linear images of this law.
  have hid : HasGaussianLaw (id : HDual → HDual) μ.val :=
    ⟨measurable_id.aemeasurable, by simpa only [Measure.map_id] using hg⟩
  refine ⟨fun I => ?_⟩
  let L : HDual →L[ℝ] (I → ℝ) :=
    ContinuousLinearMap.pi fun i => ContinuousLinearMap.apply ℝ ℝ (i : H)
  exact hid.map L

/-- Scalar moments of canonical evaluations (`sec:WNsetting`). -/
theorem CanonicalMeasure.evaluation_moments (ι : Inclusion) (μ : CanonicalMeasure ι) (f : H) :
    MemLp (evaluation f) 2 μ.val ∧ Integrable (evaluation f) μ.val ∧
      (∫ φ, evaluation f φ ∂μ.val) = 0 ∧
      Var[evaluation f; μ.val] = ‖ι.val f‖ ^ 2 := by
  have h := (CanonicalMeasure.isGaussianProcess_evaluation ι μ).hasGaussianLaw_eval f
  have hm := measurable_evaluation f
  have hmean : (∫ φ, evaluation f φ ∂μ.val) = 0 := by
    have he := integral_id_gaussianReal (μ := 0)
      (v := NNReal.mk (‖ι.val f‖ ^ 2) (sq_nonneg _))
    rw [← CanonicalMeasure.map_evaluation ι μ f, integral_map hm.aemeasurable (by fun_prop)] at he
    exact he
  refine ⟨h.memLp_two, h.integrable, hmean, ?_⟩
  have he := variance_fun_id_gaussianReal (μ := 0)
    (v := NNReal.mk (‖ι.val f‖ ^ 2) (sq_nonneg _))
  rw [← CanonicalMeasure.map_evaluation ι μ f, variance_map (by fun_prop) hm.aemeasurable] at he
  exact he


/-- Gaussian evaluation laws and polarized covariance (`sec:WNsetting`). -/
theorem CanonicalMeasure.evaluation_laws (ι : Inclusion) (μ : CanonicalMeasure ι) :
    IsGaussianProcess evaluation μ.val ∧
    (∀ f : H,
      MemLp (evaluation f) 2 μ.val ∧
      Integrable (evaluation f) μ.val ∧
      (∫ φ, evaluation f φ ∂μ.val) = 0) ∧
    ∀ f g : H,
      Integrable (fun φ => evaluation f φ * evaluation g φ) μ.val ∧
      (∫ φ, evaluation f φ * evaluation g φ ∂μ.val) =
        inner ℝ (ι.val f) (ι.val g) := by
  have : IsProbabilityMeasure μ.val := μ.property.1
  refine ⟨CanonicalMeasure.isGaussianProcess_evaluation ι μ, fun f => ?_, fun f g => ?_⟩
  · obtain ⟨h₂, h₁, h₀, _⟩ := CanonicalMeasure.evaluation_moments ι μ f
    exact ⟨h₂, h₁, h₀⟩
  · obtain ⟨hf, _, hmf, hvf⟩ := CanonicalMeasure.evaluation_moments ι μ f
    obtain ⟨hg, _, hmg, hvg⟩ := CanonicalMeasure.evaluation_moments ι μ g
    refine ⟨hf.integrable_mul hg, ?_⟩
    -- Polarize the variance identity using linearity of evaluation.
    have hsum : evaluation (f + g) = evaluation f + evaluation g := by
      funext φ
      exact φ.map_add f g
    have hp := variance_add hf hg
    rw [← hsum, (CanonicalMeasure.evaluation_moments ι μ (f + g)).2.2.2,
      hvf, hvg, covariance_eq_sub hf hg, hmf, hmg] at hp
    have hn := norm_add_sq_real (ι.val f) (ι.val g)
    rw [map_add] at hp
    dsimp only [Pi.mul_apply] at hp
    linarith

end HermiteSobolev
end
