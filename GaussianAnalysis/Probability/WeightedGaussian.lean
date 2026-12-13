module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.ProductMeasure
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Tactic

/-!
# Weighted Gaussian coordinates

The coordinate weights are the reciprocals of the square roots of the weights
in `eq:norm1` in KPZ `sec:WNsetting`. The proof uses the finite sum of the
squared weights and the unit second moment of each Gaussian marginal.
-/

public section

namespace GaussianAnalysis

open MeasureTheory ProbabilityTheory
open scoped ENNReal

private theorem summable_sq_reciprocal_hermite_weights :
    Summable (fun k : ℕ × ℕ => 1 / (4 * (1 + (k.1 : ℝ) + (k.2 : ℝ)) ^ 2) ^ 2) := by
  let p (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1) ^ 2
  have hp : Summable p := by
    have h := Real.summable_one_div_nat_pow.mpr (by decide : 1 < (2 : ℕ))
    simpa only [p, Function.comp_def, Nat.cast_succ] using h.comp_injective Nat.succ_injective
  have hp_nonneg (n : ℕ) : 0 ≤ p n := by
    dsimp [p]
    positivity
  have hprod : Summable (fun k : ℕ × ℕ => p k.1 * p k.2) := by
    refine (summable_prod_of_nonneg (fun k => mul_nonneg (hp_nonneg k.1) (hp_nonneg k.2))).2
      ⟨fun m => hp.mul_left (p m), ?_⟩
    simp_rw [tsum_mul_left]
    exact hp.mul_right _
  refine Summable.of_nonneg_of_le (fun _ => by positivity) ?_ hprod
  rintro ⟨m, n⟩
  have hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hden : ((m : ℝ) + 1) * ((n : ℝ) + 1) ≤ 4 * (1 + (m : ℝ) + (n : ℝ)) ^ 2 := by
    nlinarith only [hm, hn, mul_nonneg hm hn, sq_nonneg (m : ℝ), sq_nonneg (n : ℝ)]
  change 1 / (4 * (1 + (m : ℝ) + (n : ℝ)) ^ 2) ^ 2 ≤
    (1 / ((m : ℝ) + 1) ^ 2) * (1 / ((n : ℝ) + 1) ^ 2)
  rw [one_div_mul_one_div, ← mul_pow]
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) hden 2)

private theorem lintegral_std_gaussian_sq :
    ∫⁻ x : ℝ, ENNReal.ofReal (x ^ 2) ∂gaussianReal 0 1 = 1 := by
  have hvar := variance_fun_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal] at hvar
  have hsecond : ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 1 = 1 := by
    simpa only [sub_zero, NNReal.coe_one] using hvar
  have hLp : MemLp (fun x : ℝ => x) 2 (gaussianReal 0 1) :=
    memLp_id_gaussianReal' 2 (by norm_num)
  have hsq_integrable : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 1) :=
    hLp.integrable_sq
  rw [← ofReal_integral_eq_lintegral_ofReal hsq_integrable
    (Filter.Eventually.of_forall fun x => sq_nonneg x), hsecond, ENNReal.ofReal_one]

/-- The Gaussian coordinates weighted by the inclusion coefficients of
KPZ Appendix A, `sec:WNsetting` and `eq:norm1`, are square summable almost surely. -/
theorem ae_summable_sq_weighted_gaussian :
    ∀ᵐ ω : (ℕ × ℕ) → ℝ ∂(Measure.infinitePi (fun _ : ℕ × ℕ => gaussianReal 0 1)),
      Summable (fun k : ℕ × ℕ => (ω k / (4 * (1 + (k.1 : ℝ) + (k.2 : ℝ)) ^ 2)) ^ 2) := by
  let μ : Measure ((ℕ × ℕ) → ℝ) := Measure.infinitePi (fun _ : ℕ × ℕ => gaussianReal 0 1)
  let d (k : ℕ × ℕ) : ℝ := 4 * (1 + (k.1 : ℝ) + (k.2 : ℝ)) ^ 2
  let f (k : ℕ × ℕ) (ω : (ℕ × ℕ) → ℝ) : ℝ≥0∞ := ENNReal.ofReal ((ω k / d k) ^ 2)
  have hf (k : ℕ × ℕ) : Measurable (f k) := by
    dsimp [f]
    fun_prop
  have hsquare : Measurable (fun x : ℝ => ENNReal.ofReal (x ^ 2)) := by fun_prop
  have hcoord (k : ℕ × ℕ) :
      (∫⁻ ω, ENNReal.ofReal ((ω k) ^ 2) ∂μ) = 1 := by
    calc
      _ = ∫⁻ x : ℝ, ENNReal.ofReal (x ^ 2) ∂(μ.map (fun ω => ω k)) :=
        (lintegral_map hsquare (measurable_pi_apply k)).symm
      _ = 1 := by
        rw [show μ.map (fun ω => ω k) = gaussianReal 0 1 from Measure.infinitePi_map_eval _ k]
        exact lintegral_std_gaussian_sq
  have hintegral (k : ℕ × ℕ) :
      (∫⁻ ω, f k ω ∂μ) = ENNReal.ofReal (1 / d k ^ 2) := by
    have hfactor (x : ℝ) : (x / d k) ^ 2 = (1 / d k ^ 2) * x ^ 2 := by
      rw [div_pow, one_div, div_eq_mul_inv, mul_comm]
    have hweight : 0 ≤ 1 / d k ^ 2 := by positivity
    have hk_meas : Measurable (fun ω : (ℕ × ℕ) → ℝ => ENNReal.ofReal ((ω k) ^ 2)) := by
      fun_prop
    simp only [f, hfactor, ENNReal.ofReal_mul hweight]
    rw [lintegral_const_mul _ hk_meas, hcoord k, mul_one]
  have hfinite : (∫⁻ ω, ∑' k, f k ω ∂μ) ≠ ∞ := by
    rw [lintegral_tsum (fun k => (hf k).aemeasurable)]
    simp only [hintegral]
    exact summable_sq_reciprocal_hermite_weights.tsum_ofReal_ne_top
  have hae := ae_lt_top' (AEMeasurable.tsum (fun k => (hf k).aemeasurable)) hfinite
  filter_upwards [hae] with ω hω
  have hs := ENNReal.summable_toReal hω.ne
  simpa only [f, d, ENNReal.toReal_ofReal (sq_nonneg _)] using hs

end GaussianAnalysis

end
