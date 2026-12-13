module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Topology.Algebra.Support
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Analysis.Normed.Group.Bounded

/-! H27: the Gaussian approximate identity uniformly over all centers. -/
public section
namespace GaussianAnalysis
open MeasureTheory ProbabilityTheory
open scoped NNReal

private theorem gaussianPDFReal_zero_sub_left (τ : ℝ≥0) (x y : ℝ) :
    gaussianPDFReal 0 τ (x - y) = gaussianPDFReal x τ y := by
  unfold gaussianPDFReal
  rw [show (x - y - 0) ^ 2 = (y - x) ^ 2 by ring]

private theorem gaussianPDFReal_zero_sub_right (τ : ℝ≥0) (x y : ℝ) :
    gaussianPDFReal 0 τ (y - x) = gaussianPDFReal x τ y := by
  unfold gaussianPDFReal
  rw [sub_zero]

/-- Second moment about the mean of the Gaussian law. -/
private theorem integral_sq_sub_gaussianReal (x : ℝ) (τ : ℝ≥0) :
    Integrable (fun y : ℝ => (y - x) ^ 2) (gaussianReal x τ) ∧
      ∫ y, (y - x) ^ 2 ∂gaussianReal x τ = τ := by
  have hm : MemLp (fun y : ℝ => y - x) 2 (gaussianReal x τ) :=
    (memLp_id_gaussianReal (μ := x) (v := τ) 2).sub (memLp_const x)
  refine ⟨hm.integrable_sq, ?_⟩
  have hv := variance_id_gaussianReal (μ := x) (v := τ)
  rw [variance_eq_integral measurable_id.aemeasurable] at hv
  simp only [id] at hv
  rw [integral_id_gaussianReal] at hv
  exact hv

/-- The core estimate: `|E f(x + √τ G) - f(x)| ≤ ε/4 + 2M τ/η²` when `f` is bounded by `M` and
oscillates by less than `ε/4` on scale `η`. -/
private theorem abs_integral_gaussian_sub_le (f : ℝ → ℝ) (hf : Continuous f) {M η ε : ℝ}
    (hM : ∀ y, |f y| ≤ M) (hη : 0 < η)
    (hosc : ∀ a b : ℝ, |a - b| < η → |f a - f b| < ε / 4)
    (τ : ℝ≥0) (hτ : τ ≠ 0) (x : ℝ) :
    |(∫ y : ℝ, gaussianPDFReal x τ y * f y) - f x| ≤ ε / 4 + 2 * M / η ^ 2 * τ := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hε : 0 ≤ ε / 4 := (abs_nonneg _).trans (hosc x x (by simpa using hη)).le
  have hfi : Integrable f (gaussianReal x τ) :=
    (integrable_const M).mono' hf.aestronglyMeasurable
      (ae_of_all _ fun y => by simpa [Real.norm_eq_abs] using hM y)
  have hconst : ∫ _y : ℝ, f x ∂gaussianReal x τ = f x := by simp
  have hrw : (∫ y : ℝ, gaussianPDFReal x τ y * f y) = ∫ y, f y ∂gaussianReal x τ := by
    rw [integral_gaussianReal_eq_integral_smul hτ]
    simp only [smul_eq_mul]
  obtain ⟨hsq, hsqv⟩ := integral_sq_sub_gaussianReal x τ
  have hg : Integrable (fun y : ℝ => ε / 4 + 2 * M / η ^ 2 * (y - x) ^ 2)
      (gaussianReal x τ) := (integrable_const _).add (hsq.const_mul _)
  have hpt : ∀ y : ℝ, ‖f y - f x‖ ≤ ε / 4 + 2 * M / η ^ 2 * (y - x) ^ 2 := by
    intro y
    rw [Real.norm_eq_abs]
    have hη2 : 0 < η ^ 2 := by positivity
    have hq : 0 ≤ 2 * M / η ^ 2 * (y - x) ^ 2 := by positivity
    by_cases hy : |y - x| < η
    · linarith [hosc y x hy]
    · have hge : η ^ 2 ≤ (y - x) ^ 2 := by
        rw [← sq_abs (y - x)]
        exact pow_le_pow_left₀ hη.le (not_lt.1 hy) 2
      have h1 : 2 * M ≤ 2 * M / η ^ 2 * (y - x) ^ 2 := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hη2]
        exact mul_le_mul_of_nonneg_left hge (by positivity)
      have h2 : |f y - f x| ≤ 2 * M := by
        have := abs_sub (f y) (f x)
        linarith [hM y, hM x]
      linarith
  rw [hrw, ← hconst, ← integral_sub hfi (integrable_const _), ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hg (ae_of_all _ fun y => hpt y)).trans (le_of_eq ?_)
  rw [integral_add (integrable_const _) (hsq.const_mul _), integral_const_mul, hsqv]
  simp

theorem gaussianPDFReal_approximate_identity (f : ℝ → ℝ) (hf : Continuous f)
    (hfc : HasCompactSupport f) :
    (∀ (τ : ℝ≥0), 0 < τ → ∀ x : ℝ,
      Integrable (fun y : ℝ => gaussianPDFReal 0 τ (x - y) * f y) ∧
      Integrable (fun y : ℝ => gaussianPDFReal 0 τ (y - x) * f y)) ∧
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ τ : ℝ≥0, 0 < τ → (τ : ℝ) < δ → ∀ x : ℝ,
        |(∫ y : ℝ, gaussianPDFReal 0 τ (x - y) * f y) - f x| < ε ∧
        |(∫ y : ℝ, gaussianPDFReal 0 τ (y - x) * f y) - f x| < ε := by
  obtain ⟨M, hM⟩ := hfc.exists_bound_of_continuous hf
  have hMabs : ∀ y, |f y| ≤ M := fun y => by simpa [Real.norm_eq_abs] using hM y
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hMabs 0)
  have hint : ∀ (τ : ℝ≥0) (x : ℝ),
      Integrable (fun y : ℝ => gaussianPDFReal x τ y * f y) :=
    fun τ x => (integrable_gaussianPDFReal x τ).mul_bdd hf.aestronglyMeasurable
      (ae_of_all _ fun y => hM y)
  refine ⟨fun τ _ x => ⟨?_, ?_⟩, fun ε hε => ?_⟩
  · simpa only [gaussianPDFReal_zero_sub_left] using hint τ x
  · simpa only [gaussianPDFReal_zero_sub_right] using hint τ x
  obtain ⟨η, hη, hηf⟩ := Metric.uniformContinuous_iff.1
    (hfc.uniformContinuous_of_continuous hf) (ε / 4) (by positivity)
  have hosc : ∀ a b : ℝ, |a - b| < η → |f a - f b| < ε / 4 := fun a b hab => by
    simpa [Real.dist_eq] using hηf (a := a) (b := b) (by simpa [Real.dist_eq] using hab)
  refine ⟨ε * η ^ 2 / (4 * (2 * M + 1)), by positivity, fun τ hτ hτδ x => ?_⟩
  have hτ0 : τ ≠ 0 := ne_of_gt hτ
  have hkey := abs_integral_gaussian_sub_le f hf hMabs hη hosc τ hτ0 x
  have hsmall : 2 * M / η ^ 2 * (τ : ℝ) < ε / 4 := by
    have hη2 : 0 < η ^ 2 := by positivity
    have h1 : 2 * M / η ^ 2 * (τ : ℝ) ≤ 2 * M / η ^ 2 * (ε * η ^ 2 / (4 * (2 * M + 1))) :=
      mul_le_mul_of_nonneg_left hτδ.le (by positivity)
    have h2 : 2 * M / η ^ 2 * (ε * η ^ 2 / (4 * (2 * M + 1))) =
        ε / 4 * (2 * M / (2 * M + 1)) := by
      field_simp
    have h3 : 2 * M / (2 * M + 1) < 1 := by
      rw [div_lt_one (by positivity)]
      linarith
    have h4 : ε / 4 * (2 * M / (2 * M + 1)) < ε / 4 := by
      have := mul_lt_mul_of_pos_left h3 (by positivity : (0 : ℝ) < ε / 4)
      linarith
    linarith
  have hfin : |(∫ y : ℝ, gaussianPDFReal x τ y * f y) - f x| < ε := by linarith
  refine ⟨?_, ?_⟩
  · simpa only [gaussianPDFReal_zero_sub_left] using hfin
  · simpa only [gaussianPDFReal_zero_sub_right] using hfin

end GaussianAnalysis
end
