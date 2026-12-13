module

public import GaussianAnalysis.Probability.GaussianAbsoluteMoments

/-!
# Raw increment moment adapters
-/

@[expose] public section

namespace GreensCDRP

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-- In `eq:Q2pt`, a Gaussian increment law transfers the absolute moment at
order twice the requested exponent, including its integrability. -/
theorem raw_increment_gaussian_moment_le (γ : ℝ) (hγ : 1 < γ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {α : Type*} [MeasurableSpace α]
      (μ : Measure α) (f : α → ℝ), Measurable f → ∀ (m : ℝ) (v : ℝ≥0),
      μ.map f = gaussianReal m v →
      Integrable (fun w => |f w| ^ (2 * γ)) μ ∧
      (∫⁻ w, ENNReal.ofReal (|f w| ^ (2 * γ)) ∂μ) ≤
        ENNReal.ofReal (C * ((v : ℝ) ^ γ + |m| ^ (2 * γ))) := by
  obtain ⟨C, hC, hmoment⟩ :=
    GaussianAnalysis.gaussianReal_abs_rpow_moment_le (2 * γ) (by linarith)
  refine ⟨C, hC, ?_⟩
  intro α _ μ f hf m v hlaw
  -- Transfer the Gaussian moment through the increment map.
  obtain ⟨hint, hbound⟩ := hmoment m v
  have hintMap : Integrable (fun a : ℝ => |a| ^ (2 * γ)) (μ.map f) :=
    hlaw.symm ▸ hint
  have hintComp : Integrable (fun w => |f w| ^ (2 * γ)) μ :=
    hintMap.comp_measurable hf
  refine ⟨hintComp, ?_⟩
  -- Nonnegativity identifies the lower integral with the Bochner integral.
  rw [← ofReal_integral_eq_lintegral_ofReal hintComp
    (Filter.Eventually.of_forall (fun w => Real.rpow_nonneg (abs_nonneg _) _))]
  apply ENNReal.ofReal_le_ofReal
  calc
    (∫ w, |f w| ^ (2 * γ) ∂μ) =
        ∫ a : ℝ, |a| ^ (2 * γ) ∂gaussianReal m v := by
      rw [← hlaw]
      exact (integral_map hf.aemeasurable
        (show AEStronglyMeasurable (fun a : ℝ => |a| ^ (2 * γ)) (μ.map f) from
          hintMap.aestronglyMeasurable)).symm
    _ ≤ C * ((v : ℝ) ^ γ + |m| ^ (2 * γ)) := by
      simpa only [show 2 * γ / 2 = γ by ring] using hbound

/-- The finite lower integral in `eq:Q2pt` gives integrability of the raw
increment power and the same real integral bound. -/
theorem raw_increment_integrable_of_lintegral_le {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (f : α → ℝ) (hf : Measurable f) (γ K : ℝ) (hγ : 0 ≤ γ) (hK : 0 ≤ K)
    (hbound : (∫⁻ w, ENNReal.ofReal (|f w| ^ γ) ∂μ) ≤ ENNReal.ofReal K) :
    Integrable (fun w => |f w| ^ γ) μ ∧
      (∫ w, |f w| ^ γ ∂μ) ≤ K := by
  -- Finiteness is the missing Bochner integrability obligation.
  have hnonneg : ∀ᵐ w ∂μ, 0 ≤ |f w| ^ γ :=
    Filter.Eventually.of_forall (fun w => Real.rpow_nonneg (abs_nonneg _) _)
  have hint : Integrable (fun w => |f w| ^ γ) μ :=
    (lintegral_ofReal_ne_top_iff_integrable (by fun_prop) hnonneg).mp
      (ne_of_lt (lt_of_le_of_lt hbound ENNReal.ofReal_lt_top))
  refine ⟨hint, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnonneg] at hbound
  exact (ENNReal.ofReal_le_ofReal_iff hK).mp hbound

/-- The duration-gap step in E5 and `eq:Q2pt`: the drift coefficient
has the same increment scaling once a positive duration gap is fixed. -/
theorem raw_increment_drift_scale_le (d L δ γ : ℝ) (hd : 0 < d)
    (hdL : d ≤ L) (hδ : 0 < δ) (hδL : δ ≤ L) (hγ : 0 ≤ γ) :
    (d / L) ^ γ ≤ d ^ (γ / 2) * δ ^ (-(γ / 2)) := by
  have hL : 0 < L := lt_of_lt_of_le hd hdL
  -- The increment-to-duration ratio is at most one.
  have hratio : 0 < d / L := div_pos hd hL
  have hratio_one : d / L ≤ 1 := (div_le_one hL).mpr hdL
  have hhalf : (d / L) ^ γ ≤ (d / L) ^ (γ / 2) :=
    Real.rpow_le_rpow_of_exponent_ge hratio hratio_one (by linarith)
  -- Replace the remaining inverse duration by the fixed gap.
  calc
    (d / L) ^ γ ≤ (d / L) ^ (γ / 2) := hhalf
    _ = d ^ (γ / 2) * (L ^ (γ / 2))⁻¹ := by
      rw [Real.div_rpow hd.le hL.le, div_eq_mul_inv]
    _ ≤ d ^ (γ / 2) * (δ ^ (γ / 2))⁻¹ := by
      apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hd.le _)
      exact (inv_le_inv₀ (Real.rpow_pos_of_pos hL _)
        (Real.rpow_pos_of_pos hδ _)).mpr
          (Real.rpow_le_rpow hδ.le hδL (by linarith))
    _ = d ^ (γ / 2) * δ ^ (-(γ / 2)) := by
      rw [Real.rpow_neg hδ.le]

/-- The endpoint-polynomial step in `eq:Q2pt`: multiplying two endpoint
weights adds their exponents, with a numerical constant. -/
theorem raw_increment_endpoint_weight_le (a b p q : ℝ) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    (1 + a ^ p + b ^ p) * (1 + a ^ q + b ^ q) ≤
      9 * (1 + a ^ (p + q) + b ^ (p + q)) := by
  let R := max 1 (max a b)
  have hR : 1 ≤ R := le_max_left _ _
  have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have haR : a ≤ R := le_trans (le_max_left _ _) (le_max_right _ _)
  have hbR : b ≤ R := le_trans (le_max_right _ _) (le_max_right _ _)
  -- Each of the three summands is bounded by the power of their common maximum.
  have hweight (r : ℝ) (hr : 0 ≤ r) : 1 + a ^ r + b ^ r ≤ 3 * R ^ r := by
    have h1 := Real.one_le_rpow hR hr
    have h2 := Real.rpow_le_rpow ha haR hr
    have h3 := Real.rpow_le_rpow hb hbR hr
    linarith
  -- The maximum contributes one of the three target summands.
  have hmax : R ^ (p + q) ≤ 1 + a ^ (p + q) + b ^ (p + q) := by
    have haPow := Real.rpow_nonneg ha (p + q)
    have hbPow := Real.rpow_nonneg hb (p + q)
    rcases le_total a b with hab | hba
    · rw [show R = max 1 b by simp only [R, max_eq_right hab]]
      rcases le_total 1 b with h1b | hb1
      · rw [max_eq_right h1b]
        linarith
      · rw [max_eq_left hb1, Real.one_rpow]
        linarith
    · rw [show R = max 1 a by simp only [R, max_eq_left hba]]
      rcases le_total 1 a with h1a | ha1
      · rw [max_eq_right h1a]
        linarith
      · rw [max_eq_left ha1, Real.one_rpow]
        linarith
  calc
    _ ≤ (3 * R ^ p) * (3 * R ^ q) :=
      mul_le_mul (hweight p hp) (hweight q hq)
        (by positivity) (by positivity)
    _ = 9 * R ^ (p + q) := by rw [Real.rpow_add hRpos]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hmax (by norm_num)

/-- Taking the square root of the Gaussian moment at order twice the exponent
in `eq:Q2pt` halves both powers in its bound. -/
theorem raw_increment_gaussian_root_moment_le (γ : ℝ) (hγ : 1 < γ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {α : Type*} [MeasurableSpace α]
      (μ : Measure α) (f : α → ℝ), Measurable f → ∀ (m : ℝ) (v : ℝ≥0),
      μ.map f = gaussianReal m v →
      (∫⁻ w, ENNReal.ofReal (|f w| ^ (2 * γ)) ∂μ) ^ (1 / 2 : ℝ) ≤
        ENNReal.ofReal (C * ((v : ℝ) ^ (γ / 2) + |m| ^ γ)) := by
  obtain ⟨C, hC, hmoment⟩ := raw_increment_gaussian_moment_le γ hγ
  refine ⟨C ^ (1 / 2 : ℝ), Real.rpow_pos_of_pos hC _, ?_⟩
  intro α _ μ f hf m v hlaw
  have hbound := (hmoment μ f hf m v hlaw).2
  have hv := Real.rpow_nonneg v.coe_nonneg γ
  have hm := Real.rpow_nonneg (abs_nonneg m) (2 * γ)
  have hroot := Real.rpow_add_le_add_rpow hv hm
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
  have hpowers : ((v : ℝ) ^ γ) ^ (1 / 2 : ℝ) +
      (|m| ^ (2 * γ)) ^ (1 / 2 : ℝ) = (v : ℝ) ^ (γ / 2) + |m| ^ γ := by
    rw [← Real.rpow_mul v.coe_nonneg, ← Real.rpow_mul (abs_nonneg m)]
    congr 1 <;> congr 1 <;> ring
  calc
    _ ≤ (ENNReal.ofReal (C * ((v : ℝ) ^ γ + |m| ^ (2 * γ)))) ^ (1 / 2 : ℝ) :=
      ENNReal.rpow_le_rpow hbound (by norm_num)
    _ = ENNReal.ofReal (C ^ (1 / 2 : ℝ) *
        (((v : ℝ) ^ γ + |m| ^ (2 * γ)) ^ (1 / 2 : ℝ))) := by
      rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hC.le (add_nonneg hv hm))
        (by norm_num), Real.mul_rpow hC.le (add_nonneg hv hm)]
    _ ≤ _ := ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (hroot.trans_eq hpowers) (Real.rpow_nonneg hC.le _))

end GreensCDRP
