module

public import GaussianAnalysis.HeatKernel.DensityConvolution
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib
import GaussianAnalysis.Probability.GaussianAbsoluteMoments
import GaussianAnalysis.HeatKernel.PolynomialGaussianWeight

/-! Gaussian smoothing of a quartic Gaussian weight with explicit quarter-exponent decay.
The completed-square calculation is the deterministic tail estimate in `eq:musat-2`,
with the amended L11 variance. -/

@[expose] public section
namespace GaussianAnalysis
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-- The weighted convolution in `eq:musat-2`, amended L11: start with variance
`1/(2a)`, complete the square, bound the middle Gaussian's fourth moment, then absorb
the remaining quartic weight. The resulting decay is `a/4`, uniformly for heat
variances below both `1/2` and `1/(2a)`. -/
theorem lintegral_gaussianPDFReal_poly_exp_le_quarter {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ τ : ℝ≥0, 0 < τ →
      (τ : ℝ) ≤ min (1 / 2) (1 / (2 * a)) → ∀ y : ℝ,
      (∫⁻ x, ENNReal.ofReal (gaussianPDFReal 0 τ (x - y) *
        (1 + |x| ^ (4 : ℝ) + |y| ^ (4 : ℝ)) * Real.exp (-(a * x ^ 2)))) ≤
        ENNReal.ofReal (C * Real.exp (-(a / 4 * y ^ 2))) := by
  obtain ⟨M, hM, hmom⟩ := gaussianReal_abs_rpow_moment_le 4 (by norm_num)
  refine ⟨(1 + M) * (1 + 8 / (a / 2) ^ 2), by positivity, fun τ hτ hsmall y => ?_⟩
  have hτR : (0 : ℝ) < τ := hτ
  let b : ℝ≥0 := ⟨1 / (2 * a), by positivity⟩
  have hb : 0 < b := by change (0 : ℝ) < 1 / (2 * a); positivity
  let v : ℝ≥0 := τ * b / (τ + b)
  let m : ℝ := (b : ℝ) * y / (τ + b)
  have hv : v ≠ 0 := (div_pos (mul_pos hτ hb) (add_pos hτ hb)).ne'
  have hsum : 0 < (τ : ℝ) + b := add_pos hτR hb
  have hvτ : (v : ℝ) ≤ τ := by
    change (τ : ℝ) * b / (τ + b) ≤ τ
    rw [div_le_iff₀ hsum]
    nlinarith [sq_nonneg (τ : ℝ)]
  have hv1 : (v : ℝ) ≤ 1 := hvτ.trans ((hsmall.trans (min_le_left _ _)).trans (by norm_num))
  have hmy : |m| ≤ |y| := by
    dsimp [m]
    rw [abs_div, abs_mul, abs_of_pos (show 0 < (b : ℝ) from hb), abs_of_pos hsum,
      div_le_iff₀ hsum]
    nlinarith [mul_nonneg hτR.le (abs_nonneg y)]
  -- Completing the square leaves a Gaussian law with uniformly bounded fourth moment.
  let p : ℝ → ℝ := fun x => 1 + |x| ^ (4 : ℝ) + |y| ^ (4 : ℝ)
  have hp0 : ∀ x, 0 ≤ p x := fun x => by dsimp [p]; positivity
  have hpc : Continuous p := by
    exact (continuous_const.add
      (continuous_abs.rpow_const fun _ => Or.inr (by norm_num))).add continuous_const
  have hpi : Integrable p (gaussianReal m v) :=
    ((integrable_const 1).add (hmom m v).1).add (integrable_const _)
  have hpint : ∫ x, p x ∂gaussianReal m v ≤ (1 + M) * (1 + |y| ^ (4 : ℝ)) := by
    have hvpow : (v : ℝ) ^ ((4 : ℝ) / 2) ≤ 1 := by
      norm_num only [show (4 : ℝ) / 2 = 2 by norm_num, Real.rpow_two]
      nlinarith [v.coe_nonneg]
    have hmpow := Real.rpow_le_rpow (abs_nonneg m) hmy (by norm_num : (0 : ℝ) ≤ 4)
    dsimp [p]
    rw [integral_add (f := fun x : ℝ => 1 + |x| ^ (4 : ℝ))
      (g := fun _ : ℝ => |y| ^ (4 : ℝ)) ((integrable_const 1).add (hmom m v).1)
        (integrable_const _),
      integral_add (f := fun _ : ℝ => 1) (g := fun x : ℝ => |x| ^ (4 : ℝ))
        (integrable_const 1) (hmom m v).1]
    simp only [integral_const, probReal_univ, one_smul]
    have hmom' := (hmom m v).2.trans
      (mul_le_mul_of_nonneg_left (add_le_add hvpow hmpow) hM.le)
    linarith only [hmom']
  have hweight : ∀ x : ℝ, Real.exp (-(a * x ^ 2)) =
      Real.sqrt (2 * Real.pi * b) * gaussianPDFReal 0 b x := by
    intro x
    rw [gaussianPDFReal, sub_zero, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
    congr 1
    change -(a * x ^ 2) = -x ^ 2 / (2 * (1 / (2 * a)))
    field_simp
  have hfactor : ∀ x : ℝ, gaussianPDFReal 0 τ (x - y) * p x * Real.exp (-(a * x ^ 2)) =
      (Real.sqrt (2 * Real.pi * b) * gaussianPDFReal 0 (τ + b) y) *
        (gaussianPDFReal m v x * p x) := by
    intro x
    have hs : gaussianPDFReal 0 τ (x - y) = gaussianPDFReal 0 τ (y - x) := by
      unfold gaussianPDFReal
      congr 2
      ring
    rw [hweight, hs]
    have he := gaussianPDFReal_mul_gaussianPDFReal_zero τ b hτ hb y x
    calc _ = Real.sqrt (2 * Real.pi * b) *
          (gaussianPDFReal 0 τ (y - x) * gaussianPDFReal 0 b x) * p x := by ring
      _ = _ := by rw [he]; dsimp [m, v]; ring
  -- The outside Gaussian has decay at least a/2, since τ + 1/(2a) ≤ 1/a.
  have hout : Real.sqrt (2 * Real.pi * b) * gaussianPDFReal 0 (τ + b) y ≤
      Real.exp (-(a / 2 * y ^ 2)) := by
    have hsqrt : Real.sqrt (2 * Real.pi * b) ≤ Real.sqrt (2 * Real.pi * (τ + b)) :=
      Real.sqrt_le_sqrt (by nlinarith [Real.pi_pos])
    have hcoef : Real.sqrt (2 * Real.pi * b) * (Real.sqrt (2 * Real.pi * (τ + b)))⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one (by positivity)]
      exact hsqrt
    have hexp : Real.exp (-y ^ 2 / (2 * ((τ : ℝ) + b))) ≤
        Real.exp (-(a / 2 * y ^ 2)) := by
      apply Real.exp_le_exp.2
      rw [div_le_iff₀ (by positivity)]
      have ht := hsmall.trans (min_le_right _ _)
      have ht' : a * (τ : ℝ) ≤ 1 / 2 := by
        rw [le_div_iff₀ (by positivity)] at ht
        nlinarith
      have he : a * (1 / (2 * a)) = 1 / 2 := by field_simp
      have hasum : a * ((τ : ℝ) + b) ≤ 1 := by
        change a * ((τ : ℝ) + 1 / (2 * a)) ≤ 1
        linarith only [ht', he]
      nlinarith only [mul_le_mul_of_nonneg_right hasum (sq_nonneg y)]
    rw [gaussianPDFReal, sub_zero, NNReal.coe_add, ← mul_assoc]
    exact (mul_le_mul hcoef hexp (by positivity) (by positivity)).trans_eq (one_mul _)
  -- Integrate the middle Gaussian, leaving its controlled polynomial moment.
  have hpdens : ∫⁻ x, ENNReal.ofReal (gaussianPDFReal m v x * p x) =
      ENNReal.ofReal (∫ x, p x ∂gaussianReal m v) := by
    rw [ofReal_integral_eq_lintegral_ofReal hpi (ae_of_all _ hp0),
      gaussianReal_of_var_ne_zero m hv,
      lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF m v)
        hpc.measurable.ennreal_ofReal]
    exact lintegral_congr fun x => ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)
  calc _ = ENNReal.ofReal (Real.sqrt (2 * Real.pi * b) * gaussianPDFReal 0 (τ + b) y) *
        ENNReal.ofReal (∫ x, p x ∂gaussianReal m v) := by
          change (∫⁻ x, ENNReal.ofReal (gaussianPDFReal 0 τ (x - y) * p x *
            Real.exp (-(a * x ^ 2)))) = _
          simp_rw [hfactor, ENNReal.ofReal_mul (mul_nonneg (Real.sqrt_nonneg _)
              (gaussianPDFReal_nonneg 0 (τ + b) y))]
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hpdens]
    _ ≤ ENNReal.ofReal (Real.exp (-(a / 2 * y ^ 2))) *
        ENNReal.ofReal ((1 + M) * (1 + |y| ^ (4 : ℝ))) :=
          mul_le_mul' (ENNReal.ofReal_le_ofReal hout) (ENNReal.ofReal_le_ofReal hpint)
    _ ≤ _ := by
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
      apply ENNReal.ofReal_le_ofReal
      -- Absorb the quartic weight, spending half of the outside Gaussian decay.
      have hw := one_add_rpow_four_mul_exp_le (by positivity : 0 < a / 2) y
      calc _ = (1 + M) * ((1 + |y| ^ (4 : ℝ)) * Real.exp (-(a / 2 * y ^ 2))) := by ring
        _ ≤ (1 + M) * ((1 + 8 / (a / 2) ^ 2) * Real.exp (-(a / 2 / 2 * y ^ 2))) :=
          mul_le_mul_of_nonneg_left hw (by positivity)
        _ = _ := by rw [show a / 2 / 2 = a / 4 by ring]; ring


end GaussianAnalysis
end
