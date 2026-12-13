module

public import GreensCDRP.MeasureTheory.FormalTVRestriction
public import GreensCDRP.Frozen.Assumptions.TendstoVaguely
public import GreensCDRP.Frozen.Assumptions.ICMTopology
import GreensCDRP.Topology.ICM.Basic
import GreensCDRP.MeasureTheory.GaussianWeight
import GaussianAnalysis.HeatKernel.PolynomialGaussianWeight
import GreensCDRP.Analysis.WeightedSeries
import Mathlib

/-! Weighted formal variation estimates for `prop:conv:TV`. -/

@[expose] public section

namespace GreensCDRP
open MeasureTheory Filter Topology
open scoped ENNReal

local instance (μ : ↥icm) : IsLocallyFiniteMeasure μ.1 := by
  let := isFiniteMeasureOnCompacts_of_mem_icm_union_zero (Or.inl μ.2)
  infer_instance

/-- A positive quartic Gaussian weight is integrable against ICM data
(`prop:conv:TV`, Gaussian tail control). -/
theorem integrable_quartic_gaussian_icm (μ : ↥icm) (b : ℝ) (hb : 0 < b) :
    Integrable (fun u : ℝ => (1 + abs u ^ (4 : ℝ)) * Real.exp (-(b * u ^ 2))) μ.1 := by
  -- Absorb the polynomial using half the positive exponent.
  have hgauss := integrable_exp_of_mem_icm_union_zero (Or.inl μ.2) (half_pos hb)
  refine (hgauss.const_mul (1 + 8 / b ^ 2)).mono' (by fun_prop) ?_
  exact ae_of_all _ fun u => by
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact GaussianAnalysis.one_add_rpow_four_mul_exp_le hb u

/-- Gaussian moments of formal variation are bounded by the moments of its
positive parts (`prop:conv:TV`, exterior estimate). -/
theorem lintegral_quartic_gaussian_formalTV_le (μ ζ : ↥icm) (c a : ℝ)
    (hac : a ≤ c) :
    (∫⁻ u, ENNReal.ofReal ((1 + abs u ^ (4 : ℝ)) * Real.exp (-(c * u ^ 2)))
      ∂(formalTV μ.1 ζ.1)) ≤
    (∫⁻ u, ENNReal.ofReal ((1 + abs u ^ (4 : ℝ)) * Real.exp (-(a * u ^ 2))) ∂μ.1) +
    (∫⁻ u, ENNReal.ofReal ((1 + abs u ^ (4 : ℝ)) * Real.exp (-(c * u ^ 2))) ∂ζ.1) := by
  -- Dominate variation by the sum, then use monotonicity in the exponent.
  calc
    _ ≤ ∫⁻ u, ENNReal.ofReal ((1 + abs u ^ (4 : ℝ)) * Real.exp (-(c * u ^ 2)))
        ∂(μ.1 + ζ.1) := lintegral_mono' (formalTV_le_add μ.1 ζ.1) le_rfl
    _ = (∫⁻ u, ENNReal.ofReal ((1 + abs u ^ (4 : ℝ)) * Real.exp (-(c * u ^ 2))) ∂μ.1) +
        (∫⁻ u, ENNReal.ofReal ((1 + abs u ^ (4 : ℝ)) * Real.exp (-(c * u ^ 2))) ∂ζ.1) :=
      lintegral_add_measure _ _ _
    _ ≤ _ := add_le_add (lintegral_mono fun u => ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (neg_le_neg (mul_le_mul_of_nonneg_right hac (sq_nonneg u)))) (by positivity))) le_rfl

/-- Compact nonnegative tests vanish under vague convergence of formal variation
(`prop:conv:TV`, interior estimate). -/
theorem tendsto_lintegral_formalTV_compact (μn : ℕ → ↥icm) (μ : ↥icm)
    (hv : TendstoVaguely (fun n => formalTV (μn n).1 μ.1) 0)
    (f : ℝ → ℝ) (hf : Continuous f) (hc : HasCompactSupport f)
    (h0 : ∀ u, 0 ≤ f u) :
    Tendsto (fun n => ∫⁻ u, ENNReal.ofReal (f u) ∂(formalTV (μn n).1 μ.1))
      atTop (𝓝 0) := by
  -- Convert the integrable compact real test to its nonnegative lower integral.
  obtain ⟨hi, _, ht⟩ := hv.2.2 f hf hc
  have h := ENNReal.tendsto_ofReal ht
  simpa only [integral_zero_measure, ENNReal.ofReal_zero,
    ofReal_integral_eq_lintegral_ofReal (hi _) (ae_of_all _ h0)] using h

/-- Gaussian slack upgrades vague convergence of formal variation to weighted
lower-integral convergence (`prop:conv:TV`, exterior and interior estimates). -/
theorem tendsto_lintegral_formalTV_of_gaussian_bound_provider
    (μn : ℕ → ↥icm) (μ : ↥icm) (a b C : ℝ)
    (hab : a < b) (hb : 0 < b) (hC : 0 ≤ C)
    (hbound : (⨆ n, ∫⁻ u, ENNReal.ofReal
      ((1 + abs u ^ (4 : ℝ)) * Real.exp (-(a * u ^ 2))) ∂(μn n).1) < ∞)
    (hv : TendstoVaguely (fun n => formalTV (μn n).1 μ.1) 0)
    (f : ℝ → ℝ) (hf : Continuous f)
    (hfbound : ∀ u, 0 ≤ f u ∧ f u ≤
      C * ((1 + abs u ^ (4 : ℝ)) * Real.exp (-(b * u ^ 2)))) :
    Tendsto (fun n => ∫⁻ u, ENNReal.ofReal (f u) ∂(formalTV (μn n).1 μ.1))
      atTop (𝓝 0) := by
  -- Reserve positive slack for both the limiting ICM moment and the exterior tail.
  let c := max a (b / 2)
  have hac : a ≤ c := le_max_left _ _
  have hc : 0 < c := (half_pos hb).trans_le (le_max_right _ _)
  have hcb : c < b := max_lt hab (half_lt_self hb)
  let w : ℝ → ℝ := fun u => (1 + abs u ^ (4 : ℝ)) * Real.exp (-(c * u ^ 2))
  let ν : ℕ → Measure ℝ := fun n => formalTV (μn n).1 μ.1
  have hw : Continuous w := by
    have hp : Continuous (fun u : ℝ => abs u ^ (4 : ℝ)) :=
      continuous_abs.rpow_const (fun _ => Or.inr (by norm_num))
    exact (continuous_const.add hp).mul (by fun_prop)
  have hw0 (u : ℝ) : 0 ≤ w u := by dsimp [w]; positivity
  have hiμ := integrable_quartic_gaussian_icm μ c hc
  let B : ℝ≥0∞ := (⨆ n, ∫⁻ u, ENNReal.ofReal
      ((1 + abs u ^ (4 : ℝ)) * Real.exp (-(a * u ^ 2))) ∂(μn n).1) +
    ∫⁻ u, ENNReal.ofReal (w u) ∂μ.1
  have hB : B < ∞ := ENNReal.add_lt_top.mpr ⟨hbound,
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ hw0)).mp hiμ.hasFiniteIntegral⟩
  have hm (n : ℕ) : (∫⁻ u, ENNReal.ofReal (w u) ∂ν n) ≤ B := by
    exact (lintegral_quartic_gaussian_formalTV_le (μn n) μ c a hac).trans
      (add_le_add (le_iSup (fun n => ∫⁻ u, ENNReal.ofReal
        ((1 + abs u ^ (4 : ℝ)) * Real.exp (-(a * u ^ 2))) ∂(μn n).1) n) le_rfl)
  have hiw (n : ℕ) : Integrable w (ν n) :=
    integrable_of_lintegral_ofReal_lt_top hw hw0 ((hm n).trans_lt hB)
  have hreal (n : ℕ) : (∫ u, w u ∂ν n) ≤ B.toReal := by
    have h := ENNReal.toReal_mono hB.ne (hm n)
    rw [← ofReal_integral_eq_lintegral_ofReal (hiw n) (ae_of_all _ hw0),
      ENNReal.toReal_ofReal (integral_nonneg hw0)] at h
    exact h
  have hfw (u : ℝ) : f u ≤ C * w u := by
    refine (hfbound u).2.trans (mul_le_mul_of_nonneg_left ?_ hC)
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (neg_le_neg (mul_le_mul_of_nonneg_right hcb.le (sq_nonneg u)))) (by positivity)
  have hif (n : ℕ) : Integrable f (ν n) :=
    ((hiw n).const_mul C).mono' hf.aestronglyMeasurable
      (ae_of_all _ fun u => by rw [Real.norm_eq_abs, abs_of_nonneg (hfbound u).1]; exact hfw u)
  -- A compact cutoff has a vanishing integral by the given vague convergence.
  have hcut (K : ℕ) : Tendsto (fun n => ∫ u,
      f u * max 0 (min 1 ((K : ℝ) + 1 - abs u)) ∂ν n) atTop (𝓝 0) := by
    simpa only [integral_zero_measure, Pi.mul_apply, ν] using
      (hv.2.2 _ (by fun_prop) ((hasCompactSupport_cutoff (K : ℝ)).mul_left)).2.2
  have hic (n K : ℕ) : Integrable
      (fun u => f u * max 0 (min 1 ((K : ℝ) + 1 - abs u))) (ν n) := by
    refine (hif n).mono' (by fun_prop) (ae_of_all _ fun u => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg
      (mul_nonneg (hfbound u).1 (cutoff_nonneg _ _))]
    exact mul_le_of_le_one_right (hfbound u).1 (cutoff_le_one _ _)
  -- The Gaussian slack bounds the cutoff error uniformly in the sequence.
  have htail (n K : ℕ) : abs ((∫ u, f u ∂ν n) -
      ∫ u, f u * max 0 (min 1 ((K : ℝ) + 1 - abs u)) ∂ν n) ≤
      (C * Real.exp (-((b - c) * (K : ℝ) ^ 2))) * B.toReal := by
    rw [← integral_sub (hif n) (hic n K)]
    have he : ∀ u : ℝ, ‖f u - f u * max 0 (min 1 ((K : ℝ) + 1 - abs u))‖ ≤
        (C * Real.exp (-((b - c) * (K : ℝ) ^ 2))) * w u := by
      intro u
      have hcut0 : 0 ≤ 1 - max 0 (min 1 ((K : ℝ) + 1 - abs u)) :=
        sub_nonneg.mpr (cutoff_le_one _ _)
      rw [← mul_one_sub, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (hfbound u).1 hcut0)]
      calc
        _ ≤ (C * ((1 + abs u ^ (4 : ℝ)) * Real.exp (-(b * u ^ 2)))) *
            (1 - max 0 (min 1 ((K : ℝ) + 1 - abs u))) :=
          mul_le_mul_of_nonneg_right (hfbound u).2 hcut0
        _ = (C * (1 + abs u ^ (4 : ℝ))) *
            (Real.exp (-(b * u ^ 2)) * (1 - max 0 (min 1 ((K : ℝ) + 1 - abs u)))) := by ring
        _ ≤ (C * (1 + abs u ^ (4 : ℝ))) *
            (Real.exp (-((b - c) * (K : ℝ) ^ 2)) * Real.exp (-(c * u ^ 2))) :=
          mul_le_mul_of_nonneg_left (exp_mul_one_sub_cutoff_le hcb.le (Nat.cast_nonneg K))
            (by positivity)
        _ = _ := by dsimp [w]; ring
    have hn := norm_integral_le_of_norm_le
      ((hiw n).const_mul (C * Real.exp (-((b - c) * (K : ℝ) ^ 2)))) (ae_of_all _ he)
    rw [integral_const_mul, Real.norm_eq_abs] at hn
    exact hn.trans (mul_le_mul_of_nonneg_left (hreal n) (by positivity))
  have hdecay : Tendsto (fun K : ℕ =>
      (C * Real.exp (-((b - c) * (K : ℝ) ^ 2))) * B.toReal) atTop (𝓝 0) := by
    have ht := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (Tendsto.const_mul_atTop (sub_pos.mpr hcb)
        ((tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop))
    simpa only [mul_zero, zero_mul, Function.comp_def] using (ht.const_mul C).mul_const B.toReal
  have hlim : Tendsto (fun n => ∫ u, f u ∂ν n) atTop (𝓝 0) := by
    refine tendsto_of_forall_approx fun ε hε => ?_
    obtain ⟨K, hK⟩ := (hdecay.eventually_lt_const hε).exists
    exact ⟨_, 0, hcut K, fun n => (htail n K).trans hK.le, by simpa using hε.le⟩
  -- Nonnegativity identifies the real integral with the requested lower integral.
  have ht := ENNReal.tendsto_ofReal hlim
  simpa only [ENNReal.ofReal_zero,
    ofReal_integral_eq_lintegral_ofReal (hif _) (ae_of_all _ fun u => (hfbound u).1)] using ht

end GreensCDRP
end
