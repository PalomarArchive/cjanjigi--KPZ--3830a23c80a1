module

public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib
import GaussianAnalysis.HeatKernel.PolynomialGaussianWeight

/-!
# Gaussian smoothing of a degree-four Gaussian weight, and the reverse comparison

Proposed in the Run 105 intake audit (group HRb) for `prop:IC` (ii), (iii) and (vii) of
arXiv:2208.11255v3. Deterministic heat-kernel analysis for Mathlib's `gaussianPDFReal`:

* `lintegral_gaussianPDFReal_poly_exp_le`: for `a > 0` and variances `τ ≤ τ₀`,
  `∫ ρ(τ, u − v) (1 + |u|⁴ + |v|⁴) e^{−a u²} du ≤ C e^{−c v²}` with `C, c > 0` depending only on
  `a, τ₀` (the inner `dx` integrals of lines 1175–1177, and the corrected tail convolution of
  slip L11 at line 1276).
* `exp_poly_le_gaussianPDFReal`: for `a > 1/(2τ)` and `|u| ≤ R`,
  `c e^{−a v²} (1 + |u|⁴ + |v|⁴) ≤ ρ(τ, u − v)` (the limit comparison of line 1182).
-/

public section
namespace GaussianAnalysis
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

private theorem gaussianPDFReal_zero_eq (τ : ℝ≥0) (w : ℝ) :
    gaussianPDFReal 0 τ w = (Real.sqrt (2 * Real.pi * τ))⁻¹ * Real.exp (-w ^ 2 / (2 * τ)) := by
  unfold gaussianPDFReal
  rw [sub_zero]

theorem lintegral_gaussianPDFReal_poly_exp_le {a τ₀ : ℝ} (ha : 0 < a) (hτ₀ : 0 < τ₀) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ τ : ℝ≥0, (τ : ℝ) ≤ τ₀ → ∀ v : ℝ,
      ∫⁻ u, ENNReal.ofReal (gaussianPDFReal 0 τ (u - v) *
        (1 + |u| ^ (4 : ℝ) + |v| ^ (4 : ℝ)) * Real.exp (-(a * u ^ 2))) ≤
        ENNReal.ofReal (C * Real.exp (-(c * v ^ 2))) := by
  set A : ℝ := 1 + 8 / a ^ 2 with hA_def
  have hA1 : 1 ≤ A := by
    have : 0 ≤ 8 / a ^ 2 := by positivity
    linarith
  set p : ℝ := a / 2 with hp_def
  set q₀ : ℝ := 1 / (4 * τ₀) with hq₀_def
  have hp : 0 < p := by positivity
  have hq₀ : 0 < q₀ := by positivity
  set c₀ : ℝ := p * q₀ / (p + q₀) with hc₀_def
  have hc₀ : 0 < c₀ := by positivity
  refine ⟨Real.sqrt 2 * A * (1 + 8 / c₀ ^ 2), c₀ / 2, by positivity, by positivity,
    fun τ hττ₀ v => ?_⟩
  have hfinal : 0 ≤ Real.sqrt 2 * A * (1 + 8 / c₀ ^ 2) * Real.exp (-(c₀ / 2 * v ^ 2)) := by
    positivity
  rcases eq_or_ne τ 0 with hτ0 | hτ0
  · subst hτ0
    simp only [gaussianPDFReal_zero_var, Pi.zero_apply, zero_mul, ENNReal.ofReal_zero,
      lintegral_zero]
    exact bot_le
  have hτ : 0 < (τ : ℝ) := by
    rcases lt_or_eq_of_le τ.2 with h | h
    · exact h
    · exact absurd (NNReal.coe_eq_zero.1 h.symm) hτ0
  set q : ℝ := 1 / (4 * τ) with hq_def
  have hqq₀ : q₀ ≤ q := by
    rw [hq_def, hq₀_def]
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  set σ : ℝ≥0 := Real.toNNReal (2 * τ) with hσ_def
  have hσR : (σ : ℝ) = 2 * τ := Real.coe_toNNReal _ (by positivity)
  have hσ : σ ≠ 0 := (Real.toNNReal_pos.2 (by positivity)).ne'
  have hv4 : 0 ≤ |v| ^ (4 : ℝ) := Real.rpow_nonneg (abs_nonneg v) _
  have hpt : ∀ u : ℝ, gaussianPDFReal 0 τ (u - v) * (1 + |u| ^ (4 : ℝ) + |v| ^ (4 : ℝ)) *
      Real.exp (-(a * u ^ 2)) ≤
      (A + |v| ^ (4 : ℝ)) * Real.sqrt 2 * Real.exp (-(c₀ * v ^ 2)) *
        gaussianPDFReal v σ u := by
    intro u
    have hw := one_add_rpow_four_mul_exp_le ha u
    have hexp2 : Real.exp (-(a * u ^ 2)) ≤ Real.exp (-(a / 2 * u ^ 2)) :=
      Real.exp_le_exp.2 (by nlinarith [sq_nonneg u])
    have hpoly : (1 + |u| ^ (4 : ℝ) + |v| ^ (4 : ℝ)) * Real.exp (-(a * u ^ 2)) ≤
        (A + |v| ^ (4 : ℝ)) * Real.exp (-(p * u ^ 2)) := by
      have h1 : |v| ^ (4 : ℝ) * Real.exp (-(a * u ^ 2)) ≤
          |v| ^ (4 : ℝ) * Real.exp (-(a / 2 * u ^ 2)) :=
        mul_le_mul_of_nonneg_left hexp2 hv4
      calc (1 + |u| ^ (4 : ℝ) + |v| ^ (4 : ℝ)) * Real.exp (-(a * u ^ 2))
          = (1 + |u| ^ (4 : ℝ)) * Real.exp (-(a * u ^ 2)) +
            |v| ^ (4 : ℝ) * Real.exp (-(a * u ^ 2)) := by ring
        _ ≤ (1 + 8 / a ^ 2) * Real.exp (-(a / 2 * u ^ 2)) +
            |v| ^ (4 : ℝ) * Real.exp (-(a / 2 * u ^ 2)) := add_le_add hw h1
        _ = (A + |v| ^ (4 : ℝ)) * Real.exp (-(p * u ^ 2)) := by
            rw [hA_def, hp_def]
            ring
    have hsq : c₀ * v ^ 2 ≤ p * u ^ 2 + q * (u - v) ^ 2 := by
      have h1 : c₀ * v ^ 2 ≤ p * u ^ 2 + q₀ * (u - v) ^ 2 := by
        rw [hc₀_def, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith [sq_nonneg (p * u + q₀ * (u - v))]
      nlinarith [mul_le_mul_of_nonneg_right hqq₀ (sq_nonneg (u - v))]
    have hgauss : gaussianPDFReal 0 τ (u - v) * Real.exp (-(p * u ^ 2)) ≤
        Real.sqrt 2 * Real.exp (-(c₀ * v ^ 2)) * gaussianPDFReal v σ u := by
      rw [gaussianPDFReal_zero_eq, gaussianPDFReal, hσR]
      have hs2 : Real.sqrt (2 * Real.pi * (2 * τ)) =
          Real.sqrt 2 * Real.sqrt (2 * Real.pi * τ) := by
        rw [← Real.sqrt_mul (by norm_num)]
        congr 1
        ring
      have hpos : 0 < Real.sqrt (2 * Real.pi * τ) := by positivity
      have hs2pos : 0 < Real.sqrt 2 := by positivity
      rw [hs2, mul_inv]
      have hkey : Real.exp (-(u - v) ^ 2 / (2 * τ)) * Real.exp (-(p * u ^ 2)) ≤
          Real.exp (-(c₀ * v ^ 2)) * Real.exp (-(u - v) ^ 2 / (2 * (2 * τ))) := by
        rw [← Real.exp_add, ← Real.exp_add]
        apply Real.exp_le_exp.2
        have e1 : -(u - v) ^ 2 / (2 * τ) = -(2 * q * (u - v) ^ 2) := by
          rw [hq_def]
          field_simp
          ring
        have e2 : -(u - v) ^ 2 / (2 * (2 * τ)) = -(q * (u - v) ^ 2) := by
          rw [hq_def]
          field_simp
          ring
        rw [e1, e2]
        linarith [hsq]
      calc (Real.sqrt (2 * Real.pi * τ))⁻¹ * Real.exp (-(u - v) ^ 2 / (2 * τ)) *
            Real.exp (-(p * u ^ 2))
          = (Real.sqrt (2 * Real.pi * τ))⁻¹ *
            (Real.exp (-(u - v) ^ 2 / (2 * τ)) * Real.exp (-(p * u ^ 2))) := by ring
        _ ≤ (Real.sqrt (2 * Real.pi * τ))⁻¹ *
            (Real.exp (-(c₀ * v ^ 2)) * Real.exp (-(u - v) ^ 2 / (2 * (2 * τ)))) :=
            mul_le_mul_of_nonneg_left hkey (by positivity)
        _ = Real.sqrt 2 * Real.exp (-(c₀ * v ^ 2)) *
            ((Real.sqrt 2)⁻¹ * (Real.sqrt (2 * Real.pi * τ))⁻¹ *
              Real.exp (-(u - v) ^ 2 / (2 * (2 * τ)))) := by
            field_simp
    have hh0 : 0 ≤ gaussianPDFReal 0 τ (u - v) := gaussianPDFReal_nonneg _ _ _
    calc gaussianPDFReal 0 τ (u - v) * (1 + |u| ^ (4 : ℝ) + |v| ^ (4 : ℝ)) *
          Real.exp (-(a * u ^ 2))
        = gaussianPDFReal 0 τ (u - v) *
          ((1 + |u| ^ (4 : ℝ) + |v| ^ (4 : ℝ)) * Real.exp (-(a * u ^ 2))) := by ring
      _ ≤ gaussianPDFReal 0 τ (u - v) * ((A + |v| ^ (4 : ℝ)) * Real.exp (-(p * u ^ 2))) :=
          mul_le_mul_of_nonneg_left hpoly hh0
      _ = (A + |v| ^ (4 : ℝ)) * (gaussianPDFReal 0 τ (u - v) * Real.exp (-(p * u ^ 2))) := by
          ring
      _ ≤ (A + |v| ^ (4 : ℝ)) * (Real.sqrt 2 * Real.exp (-(c₀ * v ^ 2)) *
            gaussianPDFReal v σ u) :=
          mul_le_mul_of_nonneg_left hgauss (by positivity)
      _ = (A + |v| ^ (4 : ℝ)) * Real.sqrt 2 * Real.exp (-(c₀ * v ^ 2)) *
            gaussianPDFReal v σ u := by ring
  have hK0 : 0 ≤ (A + |v| ^ (4 : ℝ)) * Real.sqrt 2 * Real.exp (-(c₀ * v ^ 2)) := by positivity
  calc ∫⁻ u, ENNReal.ofReal (gaussianPDFReal 0 τ (u - v) *
        (1 + |u| ^ (4 : ℝ) + |v| ^ (4 : ℝ)) * Real.exp (-(a * u ^ 2)))
      ≤ ∫⁻ u, ENNReal.ofReal ((A + |v| ^ (4 : ℝ)) * Real.sqrt 2 * Real.exp (-(c₀ * v ^ 2))) *
          ENNReal.ofReal (gaussianPDFReal v σ u) :=
        lintegral_mono fun u => by
          rw [← ENNReal.ofReal_mul hK0]
          exact ENNReal.ofReal_le_ofReal (hpt u)
    _ = ENNReal.ofReal ((A + |v| ^ (4 : ℝ)) * Real.sqrt 2 * Real.exp (-(c₀ * v ^ 2))) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_gaussianPDFReal_eq_one v hσ, mul_one]
    _ ≤ ENNReal.ofReal (Real.sqrt 2 * A * (1 + 8 / c₀ ^ 2) * Real.exp (-(c₀ / 2 * v ^ 2))) := by
        apply ENNReal.ofReal_le_ofReal
        have hw := one_add_rpow_four_mul_exp_le hc₀ v
        have hAv : A + |v| ^ (4 : ℝ) ≤ A * (1 + |v| ^ (4 : ℝ)) := by nlinarith
        calc (A + |v| ^ (4 : ℝ)) * Real.sqrt 2 * Real.exp (-(c₀ * v ^ 2))
            ≤ A * (1 + |v| ^ (4 : ℝ)) * Real.sqrt 2 * Real.exp (-(c₀ * v ^ 2)) := by
              gcongr
          _ = Real.sqrt 2 * A * ((1 + |v| ^ (4 : ℝ)) * Real.exp (-(c₀ * v ^ 2))) := by ring
          _ ≤ Real.sqrt 2 * A * ((1 + 8 / c₀ ^ 2) * Real.exp (-(c₀ / 2 * v ^ 2))) :=
              mul_le_mul_of_nonneg_left hw (by positivity)
          _ = Real.sqrt 2 * A * (1 + 8 / c₀ ^ 2) * Real.exp (-(c₀ / 2 * v ^ 2)) := by ring

theorem exp_poly_le_gaussianPDFReal {τ : ℝ≥0} {a R : ℝ} (hτ : 0 < τ)
    (ha : 1 / (2 * (τ : ℝ)) < a) (hR : 0 ≤ R) :
    ∃ c : ℝ, 0 < c ∧ ∀ u v : ℝ, |u| ≤ R →
      c * Real.exp (-(a * v ^ 2)) * (1 + |u| ^ (4 : ℝ) + |v| ^ (4 : ℝ)) ≤
        gaussianPDFReal 0 τ (u - v) := by
  have hτ' : 0 < (τ : ℝ) := hτ
  set b : ℝ := 1 / (2 * (τ : ℝ)) with hb_def
  have hb : 0 < b := by positivity
  set κ : ℝ := (a - b) / 2 with hκ_def
  have hκ : 0 < κ := by rw [hκ_def]; linarith
  set L : ℝ := b + b ^ 2 / κ with hL_def
  set A : ℝ := 1 + 8 / (2 * κ) ^ 2 with hA_def
  have hA : 0 < A := by positivity
  have hR4 : 0 ≤ R ^ (4 : ℝ) := Real.rpow_nonneg hR _
  refine ⟨(Real.sqrt (2 * Real.pi * τ))⁻¹ * Real.exp (-(L * R ^ 2)) /
      ((1 + R ^ (4 : ℝ)) * A), by positivity, fun u v hu => ?_⟩
  have hquad : b * (u - v) ^ 2 ≤ (a + b) / 2 * v ^ 2 + L * u ^ 2 := by
    have h0 : 0 ≤ κ * v ^ 2 + b ^ 2 / κ * u ^ 2 + 2 * b * u * v := by
      have : κ * v ^ 2 + b ^ 2 / κ * u ^ 2 + 2 * b * u * v = (κ * v + b * u) ^ 2 / κ := by
        field_simp
        ring
      rw [this]
      positivity
    have hab : (a + b) / 2 = b + κ := by rw [hκ_def]; ring
    rw [hab, hL_def]
    nlinarith [h0]
  have hu2 : u ^ 2 ≤ R ^ 2 := by
    rw [← sq_abs u]
    exact pow_le_pow_left₀ (abs_nonneg u) hu 2
  have hL : 0 ≤ L := by positivity
  have hw := one_add_rpow_four_mul_exp_le (by positivity : 0 < 2 * κ) v
  have hpoly : (1 + |v| ^ (4 : ℝ)) * Real.exp (-(a * v ^ 2)) ≤
      A * Real.exp (-((a + b) / 2 * v ^ 2)) := by
    have hsplit : Real.exp (-(a * v ^ 2)) =
        Real.exp (-(2 * κ * v ^ 2)) * Real.exp (-(b * v ^ 2)) := by
      rw [← Real.exp_add]
      congr 1
      rw [hκ_def]
      ring
    have hsplit2 : Real.exp (-((a + b) / 2 * v ^ 2)) =
        Real.exp (-(2 * κ / 2 * v ^ 2)) * Real.exp (-(b * v ^ 2)) := by
      rw [← Real.exp_add]
      congr 1
      rw [hκ_def]
      ring
    rw [hsplit, hsplit2, ← mul_assoc, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hw (Real.exp_pos _).le
  have hu4 : |u| ^ (4 : ℝ) ≤ R ^ (4 : ℝ) :=
    Real.rpow_le_rpow (abs_nonneg u) hu (by norm_num)
  have hv4 : 0 ≤ |v| ^ (4 : ℝ) := Real.rpow_nonneg (abs_nonneg v) _
  have hpolyR : 1 + |u| ^ (4 : ℝ) + |v| ^ (4 : ℝ) ≤ (1 + R ^ (4 : ℝ)) * (1 + |v| ^ (4 : ℝ)) := by
    nlinarith [mul_nonneg hR4 hv4]
  have hexp : Real.exp (-(L * R ^ 2)) * Real.exp (-((a + b) / 2 * v ^ 2)) ≤
      Real.exp (-(u - v) ^ 2 / (2 * τ)) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    have e1 : -(u - v) ^ 2 / (2 * (τ : ℝ)) = -(b * (u - v) ^ 2) := by
      rw [hb_def]
      field_simp
    rw [e1]
    nlinarith [mul_le_mul_of_nonneg_left hu2 hL]
  rw [gaussianPDFReal_zero_eq]
  have hs : 0 < (Real.sqrt (2 * Real.pi * τ))⁻¹ := by positivity
  have hR1 : 1 + R ^ (4 : ℝ) ≠ 0 := by positivity
  have hA0 : A ≠ 0 := hA.ne'
  calc (Real.sqrt (2 * Real.pi * τ))⁻¹ * Real.exp (-(L * R ^ 2)) / ((1 + R ^ (4 : ℝ)) * A) *
        Real.exp (-(a * v ^ 2)) * (1 + |u| ^ (4 : ℝ) + |v| ^ (4 : ℝ))
      ≤ (Real.sqrt (2 * Real.pi * τ))⁻¹ * Real.exp (-(L * R ^ 2)) / ((1 + R ^ (4 : ℝ)) * A) *
        Real.exp (-(a * v ^ 2)) * ((1 + R ^ (4 : ℝ)) * (1 + |v| ^ (4 : ℝ))) :=
        mul_le_mul_of_nonneg_left hpolyR (by positivity)
    _ = (Real.sqrt (2 * Real.pi * τ))⁻¹ * Real.exp (-(L * R ^ 2)) / A *
        ((1 + |v| ^ (4 : ℝ)) * Real.exp (-(a * v ^ 2))) := by
        field_simp
    _ ≤ (Real.sqrt (2 * Real.pi * τ))⁻¹ * Real.exp (-(L * R ^ 2)) / A *
        (A * Real.exp (-((a + b) / 2 * v ^ 2))) :=
        mul_le_mul_of_nonneg_left hpoly (by positivity)
    _ = (Real.sqrt (2 * Real.pi * τ))⁻¹ *
        (Real.exp (-(L * R ^ 2)) * Real.exp (-((a + b) / 2 * v ^ 2))) := by
        field_simp
    _ ≤ (Real.sqrt (2 * Real.pi * τ))⁻¹ * Real.exp (-(u - v) ^ 2 / (2 * τ)) :=
        mul_le_mul_of_nonneg_left hexp hs.le

end GaussianAnalysis
end
