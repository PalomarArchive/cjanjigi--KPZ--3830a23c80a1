module

public import GreensCDRP.Convergence.WeightedFormalTV
public import GreensCDRP.MeasureTheory.FormalTVIntegral
public import GaussianAnalysis.HeatKernel.GaussianShiftBound
public import GreensCDRP.Frozen.Polymer.IsM2MPolymer
public import GreensCDRP.Convergence.PartitionKernel
import Mathlib

/-! Analytic steps in the Dirac-boundary limit of `prop:conv:TV`, with E8. -/

@[expose] public section

namespace GreensCDRP

open Filter MeasureTheory Set Topology
open scoped ENNReal

namespace DiracTVLimit

/-- Equal boundaries have zero formal variation, as used in `prop:conv:TV`. -/
theorem formalTV_self (μ : Measure ℝ) [IsLocallyFiniteMeasure μ] : formalTV μ μ = 0 := by
  simp only [formalTV, sub_self, SignedMeasure.totalVariation_zero, iSup_const]

/-- Strict Gaussian slack absorbs a fixed endpoint and gives vanishing weighted
variation in `prop:conv:TV` (E8). -/
theorem weighted_limit (μn : ℕ → ↥icm) (μ : ↥icm) (a b c D v : ℝ)
    (hab : a < b) (hb : 0 < b) (hbc : b < c) (hc : 0 < c) (hD : 0 ≤ D)
    (hbound : (⨆ n, ∫⁻ u, ENNReal.ofReal
      ((1 + |u| ^ (4 : ℝ)) * Real.exp (-(a * u ^ 2))) ∂(μn n).1) < ∞)
    (hv : TendstoVaguely (fun n =>
      letI := isFiniteMeasureOnCompacts_of_mem_icm_union_zero (Or.inl (μn n).2)
      letI := isFiniteMeasureOnCompacts_of_mem_icm_union_zero (Or.inl μ.2)
      formalTV (μn n).1 μ.1) 0)
    (f : ℝ → ℝ) (hf : Continuous f)
    (hfbound : ∀ u, 0 ≤ f u ∧ f u ≤
      D * ((1 + |u| ^ (4 : ℝ) + |v| ^ (4 : ℝ)) * Real.exp (-(c * (u-v)^2)))) :
    (∀ n, Integrable f (μn n).1) ∧ Integrable f μ.1 ∧
      Tendsto (fun n =>
        letI := isFiniteMeasureOnCompacts_of_mem_icm_union_zero (Or.inl (μn n).2)
        letI := isFiniteMeasureOnCompacts_of_mem_icm_union_zero (Or.inl μ.2)
        ∫⁻ u, ENNReal.ofReal (f u) ∂formalTV (μn n).1 μ.1) atTop (𝓝 0) := by
  let (ν : ↥icm) : IsFiniteMeasureOnCompacts ν.1 :=
    isFiniteMeasureOnCompacts_of_mem_icm_union_zero (Or.inl ν.2)
  -- Complete the square while retaining the positive exponent b.
  obtain ⟨C, hC, hshift⟩ := GaussianAnalysis.exists_shifted_gaussian_weight_bound
    4 b c |v| (by norm_num) hbc hc (abs_nonneg v)
  have hdom (u : ℝ) : f u ≤
      (D*C) * ((1 + |u| ^ (4 : ℝ)) * Real.exp (-(b * u ^ 2))) := by
    calc
      f u ≤ D * ((1 + |u| ^ (4 : ℝ) + |v| ^ (4 : ℝ)) *
          Real.exp (-(c * (u-v)^2))) := (hfbound u).2
      _ ≤ D * (C * ((1 + |u| ^ (4 : ℝ)) * Real.exp (-(b*u^2)))) :=
        mul_le_mul_of_nonneg_left (hshift u v le_rfl) hD
      _ = _ := by ring
  have hi (ν : ↥icm) : Integrable f ν.1 := by
    refine ((integrable_quartic_gaussian_icm ν b hb).const_mul (D*C)).mono'
      hf.aestronglyMeasurable (ae_of_all _ fun u => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hfbound u).1]
    exact hdom u
  -- Apply the compact-and-tail weighted formal variation theorem.
  exact ⟨fun n => hi (μn n), hi μ,
    tendsto_lintegral_formalTV_of_gaussian_bound_provider μn μ a b (D*C) hab hb
      (mul_nonneg hD hC.le) hbound hv f hf (fun u => ⟨(hfbound u).1, hdom u⟩)⟩

/-- Vanishing weighted formal variation gives convergence of nonnegative real
integrals, as used for compact boundary tests in `prop:conv:TV`. -/
theorem integral_tendsto_of_weighted_formalTV (μn : ℕ → Measure ℝ) (μ : Measure ℝ)
    [∀ n, IsLocallyFiniteMeasure (μn n)] [IsLocallyFiniteMeasure μ]
    (f : ℝ → ℝ) (hf : Measurable f) (hf₀ : ∀ u, 0 ≤ f u)
    (hin : ∀ n, Integrable f (μn n)) (hi : Integrable f μ)
    (hlim : Tendsto (fun n => ∫⁻ u, ENNReal.ofReal (f u) ∂formalTV (μn n) μ)
      atTop (𝓝 0)) :
    Tendsto (fun n => ∫ u, f u ∂μn n) atTop (𝓝 (∫ u, f u ∂μ)) := by
  -- Bound the absolute difference of the two real integrals.
  have habs : Tendsto (fun n => ENNReal.ofReal
      |(∫ u, f u ∂μn n) - ∫ u, f u ∂μ|) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => bot_le) (fun n =>
      ofReal_abs_integral_sub_le_formalTV_provider (μn n) μ f hf hf₀ (hin n) hi)
  have hreal : Tendsto (fun n => |(∫ u, f u ∂μn n) - ∫ u, f u ∂μ|)
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.toReal_ofReal (abs_nonneg _),
      ENNReal.toReal_zero] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp habs
  exact tendsto_iff_dist_tendsto_zero.mpr (by simpa only [Real.dist_eq] using hreal)

/-- Vague convergence of the boundary's formal variation to zero implies vague
boundary convergence (`prop:conv:TV`, before applying `prop:conv:part`). -/
theorem tendstoVaguely_of_formalTV (μn : ℕ → ↥icm) (μ : ↥icm)
    (hv : TendstoVaguely (fun n =>
      letI := isFiniteMeasureOnCompacts_of_mem_icm_union_zero (Or.inl (μn n).2)
      letI := isFiniteMeasureOnCompacts_of_mem_icm_union_zero (Or.inl μ.2)
      formalTV (μn n).1 μ.1) 0) :
    TendstoVaguely (fun n => (μn n).1) μ.1 := by
  let (ν : ↥icm) : IsFiniteMeasureOnCompacts ν.1 :=
    isFiniteMeasureOnCompacts_of_mem_icm_union_zero (Or.inl ν.2)
  refine ⟨inferInstance, fun _ => inferInstance, fun φ hφ hc => ?_⟩
  have hi (ν : ↥icm) : Integrable φ ν.1 := hφ.integrable_of_hasCompactSupport hc
  -- Nonnegative compact tests are controlled directly by their variation integral.
  have htest (f : ℝ → ℝ) (hf : Continuous f) (hfc : HasCompactSupport f)
      (hf₀ : ∀ u, 0 ≤ f u) :
      Tendsto (fun n => ∫ u, f u ∂(μn n).1) atTop (𝓝 (∫ u, f u ∂μ.1)) :=
    integral_tendsto_of_weighted_formalTV (fun n => (μn n).1) μ.1 f hf.measurable hf₀
      (fun _ => hf.integrable_of_hasCompactSupport hfc)
      (hf.integrable_of_hasCompactSupport hfc)
      (tendsto_lintegral_formalTV_compact μn μ hv f hf hfc hf₀)
  -- Subtract the positive and negative parts to recover every real compact test.
  have hp := htest (fun u => max (φ u) 0) (hφ.max continuous_const)
    (hc.comp_left (g := fun r : ℝ => max r 0) (max_self 0)) (fun _ => le_max_right _ _)
  have hn := htest (fun u => max (-φ u) 0) (hφ.neg.max continuous_const)
    (hc.neg.comp_left (g := fun r : ℝ => max r 0) (max_self 0)) (fun _ => le_max_right _ _)
  have heq (ν : ↥icm) :
      (∫ u, max (φ u) 0 ∂ν.1) - (∫ u, max (-φ u) 0 ∂ν.1) = ∫ u, φ u ∂ν.1 := by
    have hip : Integrable (fun u => max (φ u) 0) ν.1 :=
      (hφ.max continuous_const).integrable_of_hasCompactSupport
        (hc.comp_left (g := fun r : ℝ => max r 0) (max_self 0))
    have hin : Integrable (fun u => max (-φ u) 0) ν.1 :=
      (hφ.neg.max continuous_const).integrable_of_hasCompactSupport
        (hc.neg.comp_left (g := fun r : ℝ => max r 0) (max_self 0))
    rw [← integral_sub hip hin]
    exact integral_congr_ae (ae_of_all _ fun u => max_zero_sub_max_neg_zero_eq_self (φ u))
  exact ⟨fun n => hi (μn n), hi μ, by simpa only [heq] using hp.sub hn⟩

/-- Strict Gaussian slack bounds either Dirac-pair quartic moment required by
`prop:conv:part` in the proof of `prop:conv:TV` (E8). -/
theorem dirac_moment_bound (μn : ℕ → ↥icm) (a b v : ℝ)
    (hab : a < b) (hb : 0 < b)
    (hbound : (⨆ n, ∫⁻ u, ENNReal.ofReal
      ((1 + |u| ^ (4 : ℝ)) * Real.exp (-(a * u ^ 2))) ∂(μn n).1) < ∞) :
    (⨆ n, ∫⁻ u, ENNReal.ofReal
      ((1 + |u| ^ (4 : ℝ) + |v| ^ (4 : ℝ)) *
        Real.exp (-(b * (u-v)^2))) ∂(μn n).1) < ∞ := by
  -- Complete the square with the gap b-a before integrating.
  obtain ⟨C, hC, hshift⟩ := GaussianAnalysis.exists_shifted_gaussian_weight_bound
    4 a b |v| (by norm_num) hab hb (abs_nonneg v)
  refine lt_of_le_of_lt (b := ENNReal.ofReal C * (⨆ n, ∫⁻ u, ENNReal.ofReal
    ((1 + |u| ^ (4 : ℝ)) * Real.exp (-(a * u ^ 2))) ∂(μn n).1))
    (iSup_le fun n => ?_) (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hbound)
  calc
    _ ≤ ∫⁻ u, ENNReal.ofReal (C *
        ((1 + |u| ^ (4 : ℝ)) * Real.exp (-(a * u ^ 2)))) ∂(μn n).1 :=
      lintegral_mono fun u => ENNReal.ofReal_le_ofReal (hshift u v le_rfl)
    _ = ENNReal.ofReal C * (∫⁻ u, ENNReal.ofReal
        ((1 + |u| ^ (4 : ℝ)) * Real.exp (-(a * u ^ 2))) ∂(μn n).1) := by
      simp_rw [ENNReal.ofReal_mul hC.le]
      rw [lintegral_const_mul _ (by fun_prop)]
    _ ≤ _ := mul_le_mul_right (le_iSup (fun n => ∫⁻ u, ENNReal.ofReal
      ((1 + |u| ^ (4 : ℝ)) * Real.exp (-(a * u ^ 2))) ∂(μn n).1) n) _

/-- If the two variation numerators vanish and all three normalizers have the
same positive finite limit, the four-term estimate in `prop:m2mbasic(v)` gives
full variation convergence, as used in `prop:conv:TV`. -/
theorem four_term_limit (V a₁₁ a₁₂ a₂₂ J₁ J₂ : ℕ → ℝ≥0∞) (A : ℝ≥0∞)
    (hA₀ : A ≠ 0) (hA : A ≠ ∞)
    (h₁₁ : Tendsto a₁₁ atTop (𝓝 A)) (h₁₂ : Tendsto a₁₂ atTop (𝓝 A))
    (h₂₂ : Tendsto a₂₂ atTop (𝓝 A))
    (hJ₁ : Tendsto J₁ atTop (𝓝 0)) (hJ₂ : Tendsto J₂ atTop (𝓝 0))
    (hbound : ∀ n, V n / 2 ≤ J₁ n / a₁₁ n +
      a₁₂ n * (((a₁₁ n)⁻¹ - (a₁₂ n)⁻¹) + ((a₁₂ n)⁻¹ - (a₁₁ n)⁻¹)) +
      J₂ n / a₁₂ n +
      a₂₂ n * (((a₁₂ n)⁻¹ - (a₂₂ n)⁻¹) + ((a₂₂ n)⁻¹ - (a₁₂ n)⁻¹))) :
    Tendsto V atTop (𝓝 0) := by
  have hi₁₁ : Tendsto (fun n => (a₁₁ n)⁻¹) atTop (𝓝 A⁻¹) := tendsto_inv_iff.mpr h₁₁
  have hi₁₂ : Tendsto (fun n => (a₁₂ n)⁻¹) atTop (𝓝 A⁻¹) := tendsto_inv_iff.mpr h₁₂
  have hi₂₂ : Tendsto (fun n => (a₂₂ n)⁻¹) atTop (𝓝 A⁻¹) := tendsto_inv_iff.mpr h₂₂
  have hiA : A⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr hA₀
  -- Each reciprocal difference tends to zero.
  have hd₁ : Tendsto (fun n =>
      ((a₁₁ n)⁻¹ - (a₁₂ n)⁻¹) + ((a₁₂ n)⁻¹ - (a₁₁ n)⁻¹)) atTop (𝓝 0) := by
    simpa only [tsub_self, add_zero] using
      (ENNReal.Tendsto.sub hi₁₁ hi₁₂ (Or.inl hiA)).add
        (ENNReal.Tendsto.sub hi₁₂ hi₁₁ (Or.inl hiA))
  have hd₂ : Tendsto (fun n =>
      ((a₁₂ n)⁻¹ - (a₂₂ n)⁻¹) + ((a₂₂ n)⁻¹ - (a₁₂ n)⁻¹)) atTop (𝓝 0) := by
    simpa only [tsub_self, add_zero] using
      (ENNReal.Tendsto.sub hi₁₂ hi₂₂ (Or.inl hiA)).add
        (ENNReal.Tendsto.sub hi₂₂ hi₁₂ (Or.inl hiA))
  -- The finite positive limit permits division and multiplication in all four terms.
  have ht₁ := ENNReal.Tendsto.div hJ₁ (Or.inr hA₀) h₁₁ (Or.inl hA)
  have ht₂ := ENNReal.Tendsto.mul h₁₂ (Or.inl hA₀) hd₁ (Or.inr hA)
  have ht₃ := ENNReal.Tendsto.div hJ₂ (Or.inr hA₀) h₁₂ (Or.inl hA)
  have ht₄ := ENNReal.Tendsto.mul h₂₂ (Or.inl hA₀) hd₂ (Or.inr hA)
  have hhalf : Tendsto (fun n => V n / 2) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by
      simpa only [ENNReal.zero_div, mul_zero, add_zero] using ((ht₁.add ht₂).add ht₃).add ht₄)
      (fun _ => bot_le) hbound
  -- Restore the factor two in the full signed variation mass.
  simpa only [ENNReal.div_mul_cancel (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    (by norm_num : (2 : ℝ≥0∞) ≠ ∞), zero_mul] using
      ENNReal.Tendsto.mul_const hhalf (Or.inr (by norm_num : (2 : ℝ≥0∞) ≠ ∞))

end DiracTVLimit
end GreensCDRP
end
