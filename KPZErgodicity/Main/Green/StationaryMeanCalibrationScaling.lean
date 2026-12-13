module

public import KPZErgodicity.Main.Green.StationaryMeanCalibrationCovariance
public import KPZErgodicity.Main.Green.StationaryMeanAux
public import PathLaws.Brownian.DriftedLawsAux
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

@[expose] public section

/-! # Exact Brownian scaling of the stationary calibration masses

Source: `SHE`, `lm:stat`, stationary calibration, and route B referee
report, §4 (mollification and scaling). The spatial substitution is made
on each continuous path; the same path map preserves the original law.
-/

open MeasureTheory ProbabilityTheory

namespace KPZErgodicity.StationaryMean

/-- The path scaling in the stationary calibration is measurable;
`SHE`, `lm:stat`, route B referee report, §4. -/
theorem measurable_calibration_path_scaling (a : ℝ) :
    Measurable (PathLaws.rescaleBrownianPath a⁻¹ (Real.sqrt a)) := by
  let t : C(ℝ, ℝ) := ⟨fun x => a⁻¹ * x, by fun_prop⟩
  change Measurable (fun B : C(ℝ, ℝ) => Real.sqrt a • B.comp t)
  have ht : Continuous (fun B : C(ℝ, ℝ) => B.comp t) :=
    ContinuousMap.continuous_precomp t
  exact (ht.const_smul (Real.sqrt a)).measurable

/-- Brownian scaling preserves the very same centered unit-variance law;
`SHE`, `lm:stat`, route B referee report, §4. -/
theorem measurePreserving_calibration_path_scaling
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (a : ℝ) (ha : 0 < a) :
    MeasurePreserving (PathLaws.rescaleBrownianPath a⁻¹ (Real.sqrt a)) BM BM := by
  have hsqrt : Real.sqrt a ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
  -- The rescaled diffusivity is a * a⁻¹ = 1 and its drift is zero.
  have hscale := PathLaws.is_two_sided_brownian_with_drift_rescale_provider
    BM (fun B => B) 1 0 hBM a⁻¹ (Real.sqrt a) (inv_ne_zero ha.ne') hsqrt
  rw [Real.sq_sqrt ha.le, abs_of_pos (inv_pos.mpr ha), mul_one,
    mul_inv_cancel₀ ha.ne', mul_zero] at hscale
  have hlaw := PathLaws.identDistrib_two_sided_brownian_with_drift_provider
    BM BM _ (fun B => B) 1 0 hscale hBM
  exact ⟨measurable_calibration_path_scaling a,
    hlaw.map_eq.trans (Measure.map_id)⟩

private theorem scaled_mass_integrand (a q : ℝ) (ha : 0 < a)
    (B : C(ℝ, ℝ)) (x : ℝ) :
    calibrationDensity q x * Real.exp (q * (Real.sqrt a)⁻¹ *
      PathLaws.rescaleBrownianPath a⁻¹ (Real.sqrt a) B x) =
      (q / 2) * (Real.exp (-q * a * |a⁻¹ * x|) *
        Real.exp (q * B (a⁻¹ * x))) := by
  have hsqrt : Real.sqrt a ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
  have habs : a * |a⁻¹ * x| = |x| := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr ha), ← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul]
  change q * Real.exp (-q * |x|) / 2 *
    Real.exp (q * (Real.sqrt a)⁻¹ * (Real.sqrt a * B (a⁻¹ * x))) = _
  rw [show q * (Real.sqrt a)⁻¹ * (Real.sqrt a * B (a⁻¹ * x)) =
    q * B (a⁻¹ * x) by field_simp]
  rw [show -q * a * |a⁻¹ * x| = -q * |x| by rw [mul_assoc, habs]]
  ring

private theorem scaled_mass (a q : ℝ) (ha : 0 < a) (hq : 0 < q)
    (B : C(ℝ, ℝ)) :
    (Integrable (fun x => calibrationDensity q x * Real.exp (q * (Real.sqrt a)⁻¹ *
      PathLaws.rescaleBrownianPath a⁻¹ (Real.sqrt a) B x)) ↔
      Integrable (fun x => Real.exp (-q * a * |x|) * Real.exp (q * B x))) ∧
    (∫ x, Real.exp (-q * a * |x|) * Real.exp (q * B x)) =
      (2 / (q * a)) * (∫ x, calibrationDensity q x *
        Real.exp (q * (Real.sqrt a)⁻¹ *
          PathLaws.rescaleBrownianPath a⁻¹ (Real.sqrt a) B x)) := by
  -- Substitute x/a in Lebesgue measure, including its Jacobian a.
  simp_rw [scaled_mass_integrand a q ha B]
  constructor
  · rw [integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (by positivity))]
    exact integrable_comp_mul_left_iff
      (fun x : ℝ => Real.exp (-q * a * |x|) * Real.exp (q * B x))
      (inv_ne_zero ha.ne')
  · have hchange := Measure.integral_comp_inv_mul_left
      (fun x : ℝ => Real.exp (-q * a * |x|) * Real.exp (q * B x)) a
    rw [abs_of_pos ha, smul_eq_mul] at hchange
    rw [integral_const_mul, hchange]
    field_simp

/-- Both literal masses are finite and positive almost surely at every
positive decay; `SHE`, `lm:stat`, route B referee report, §4. -/
theorem brownian_calibration_mass_domain
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (a q : ℝ) (ha : 0 < a) (hq : 0 < q) :
    ∀ᵐ B ∂BM, Integrable (fun x => Real.exp (-q * a * |x|) * Real.exp (q * B x)) ∧
      0 < ∫ x, Real.exp (-q * a * |x|) * Real.exp (q * B x) := by
  have hb := (PathLaws.isTwoSidedBrownianReal_iff_drift_one_zero_provider
    BM (fun B => B)).mpr hBM
  -- Sublinearity leaves half of the prescribed spatial decay.
  filter_upwards [PathLaws.brownian_two_sided_ae_linear_growth_provider BM
    (fun _ : Unit => fun B => B) (fun _ => hb.1) (fun _ => hb.2.1)] with B hB
  obtain ⟨A, _, hA⟩ := (hB (a / 2) (half_pos ha)).2
  have hi := integrable_test_mul_exp_of_linear_envelope
    (⟨fun x => Real.exp (-q * a * |x|), by fun_prop⟩ : C(ℝ, ℝ))
    (q • B) (q * a) (q * (a / 2)) 1 (q * A)
    (mul_lt_mul_of_pos_left (half_lt_self ha) hq)
    (fun x => by simp only [ContinuousMap.coe_mk, abs_of_pos (Real.exp_pos _), one_mul, neg_mul, le_refl])
    (fun x => by
      change q * B x ≤ q * A + q * (a / 2) * |x|
      have h := mul_le_mul_of_nonneg_left ((le_abs_self (B x)).trans (hA () x)) hq.le
      convert h using 1
      ring)
  change Integrable (fun x => Real.exp (-q * a * |x|) * Real.exp (q * B x)) at hi
  exact ⟨hi, integral_pos_of_integrable_nonneg_nonzero (by fun_prop) hi
    (fun _ => (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le)
    (x := 0) (mul_pos (Real.exp_pos _) (Real.exp_pos _)).ne'⟩

/-- The two exact spatial mass identities, with their integrability,
under one common path scaling; `SHE`, `lm:stat`, route B referee report, §4. -/
theorem brownian_calibration_mass_scaling
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (a : ℝ) (ha : 0 < a) :
    let r := (Real.sqrt a)⁻¹
    let D := PathLaws.rescaleBrownianPath a⁻¹ (Real.sqrt a)
    ∀ᵐ B ∂BM,
      Integrable (fun x => Real.exp (-a * |x|) * Real.exp (B x)) ∧
      Integrable (fun x => Real.exp (-2 * a * |x|) * Real.exp (2 * B x)) ∧
      Integrable (fun x => calibrationDensity 1 x * Real.exp (r * D B x)) ∧
      Integrable (fun x => calibrationDensity 2 x * Real.exp (2 * r * D B x)) ∧
      (∫ x, Real.exp (-a * |x|) * Real.exp (B x)) =
        (2 / a) * (∫ x, calibrationDensity 1 x * Real.exp (r * D B x)) ∧
      (∫ x, Real.exp (-2 * a * |x|) * Real.exp (2 * B x)) =
        (1 / a) * (∫ x, calibrationDensity 2 x * Real.exp (2 * r * D B x)) := by
  dsimp only
  filter_upwards [brownian_calibration_mass_domain BM hBM a 1 ha (by norm_num),
    brownian_calibration_mass_domain BM hBM a 2 ha (by norm_num)] with B hM hN
  have h₁ := scaled_mass a 1 ha (by norm_num) B
  have h₂ := scaled_mass a 2 ha (by norm_num) B
  simp only [neg_mul, one_mul] at h₁ h₂ hM hN ⊢
  rw [show 2 / (2 * a) = 1 / a by field_simp] at h₂
  exact ⟨hM.1, hN.1, h₁.1.mpr hM.1, h₂.1.mpr hN.1, h₁.2, h₂.2⟩

private theorem measurable_scaled_mass (q c : ℝ) :
    Measurable (fun B : C(ℝ, ℝ) =>
      ∫ x, calibrationDensity q x * Real.exp (c * B x)) := by
  have hm : Measurable (fun v : C(ℝ, ℝ) × ℝ =>
      calibrationDensity q v.2 * Real.exp (c * v.1 v.2)) :=
    (by unfold calibrationDensity; fun_prop : Measurable (calibrationDensity q)).comp
      measurable_snd |>.mul (continuous_eval.measurable.const_mul c).exp
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

private theorem ratio_scalars (a X Y : ℝ) (ha : 0 < a) :
    ((1 / a) * Y) / ((2 / a) * X) ^ 2 = (a / 4) * (Y / X ^ 2) := by
  by_cases hX : X = 0
  · simp only [hX, mul_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0), div_zero]
  · field_simp
    ring

/-- The two expectation identities for stationary calibration on the original
Brownian law, with explicit finiteness guards and equivalences of integrability;
`SHE`, `lm:stat`, route B referee report, §4. No reciprocal or ratio
expansion is needed for this change of variables. -/
theorem brownian_calibration_expectation_scaling
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (a : ℝ) (ha : 0 < a) :
    let r := (Real.sqrt a)⁻¹
    let M := fun B : C(ℝ, ℝ) => ∫ x, Real.exp (-a * |x|) * Real.exp (B x)
    let N := fun B : C(ℝ, ℝ) => ∫ x, Real.exp (-2 * a * |x|) * Real.exp (2 * B x)
    let A := fun B : C(ℝ, ℝ) => ∫ x, calibrationDensity 1 x * Real.exp (r * B x)
    let C := fun B : C(ℝ, ℝ) => ∫ x, calibrationDensity 2 x * Real.exp (2 * r * B x)
    (Integrable (fun B => (M B)⁻¹) BM ↔ Integrable (fun B => (A B)⁻¹) BM) ∧
    (Integrable (fun B => N B / (M B) ^ 2) BM ↔
      Integrable (fun B => C B / (A B) ^ 2) BM) ∧
    (Integrable (fun B => (A B)⁻¹) BM →
      (∫ B, (M B)⁻¹ ∂BM) = (a / 2) * (∫ B, (A B)⁻¹ ∂BM)) ∧
    (Integrable (fun B => C B / (A B) ^ 2) BM →
      (∫ B, N B / (M B) ^ 2 ∂BM) = (a / 4) * (∫ B, C B / (A B) ^ 2 ∂BM)) := by
  let r := (Real.sqrt a)⁻¹
  let D := PathLaws.rescaleBrownianPath a⁻¹ (Real.sqrt a)
  let M := fun B : C(ℝ, ℝ) => ∫ x, Real.exp (-a * |x|) * Real.exp (B x)
  let N := fun B : C(ℝ, ℝ) => ∫ x, Real.exp (-2 * a * |x|) * Real.exp (2 * B x)
  let A := fun B : C(ℝ, ℝ) => ∫ x, calibrationDensity 1 x * Real.exp (r * B x)
  let C := fun B : C(ℝ, ℝ) => ∫ x, calibrationDensity 2 x * Real.exp (2 * r * B x)
  change (Integrable (fun B => (M B)⁻¹) BM ↔ Integrable (fun B => (A B)⁻¹) BM) ∧
    (Integrable (fun B => N B / (M B) ^ 2) BM ↔
      Integrable (fun B => C B / (A B) ^ 2) BM) ∧
    (Integrable (fun B => (A B)⁻¹) BM →
      (∫ B, (M B)⁻¹ ∂BM) = (a / 2) * (∫ B, (A B)⁻¹ ∂BM)) ∧
    (Integrable (fun B => C B / (A B) ^ 2) BM →
      (∫ B, N B / (M B) ^ 2 ∂BM) = (a / 4) * (∫ B, C B / (A B) ^ 2 ∂BM))
  have hD : MeasurePreserving D BM BM := measurePreserving_calibration_path_scaling BM hBM a ha
  have hAm : Measurable A := measurable_scaled_mass 1 r
  have hCm : Measurable C := measurable_scaled_mass 2 (2 * r)
  have hIm : Measurable (fun B => (A B)⁻¹) := hAm.inv
  have hRm : Measurable (fun B => C B / (A B) ^ 2) := hCm.div (hAm.pow_const 2)
  -- Cancel the scalar factors using real inversion, also at zero masses.
  have hscalar : ∀ᵐ B ∂BM,
      (M B)⁻¹ = (a / 2) * (A (D B))⁻¹ ∧
      N B / (M B) ^ 2 = (a / 4) * (C (D B) / (A (D B)) ^ 2) := by
    filter_upwards [brownian_calibration_mass_scaling BM hBM a ha] with B hB
    have hM : M B = (2 / a) * A (D B) := hB.2.2.2.2.1
    have hN : N B = (1 / a) * C (D B) := hB.2.2.2.2.2
    rw [hM, hN]
    constructor
    · rw [mul_inv_rev, inv_div]
      exact mul_comm _ _
    · exact ratio_scalars a _ _ ha
  -- Measurable path integrals allow both finiteness and expectation to pass
  -- through the measure-preserving map, without any moment-expansion input.
  have hI : (fun B => (M B)⁻¹) =ᵐ[BM] (fun B => (a / 2) * (A (D B))⁻¹) :=
    hscalar.mono fun _ h => h.1
  have hR : (fun B => N B / (M B) ^ 2) =ᵐ[BM]
      (fun B => (a / 4) * (C (D B) / (A (D B)) ^ 2)) := hscalar.mono fun _ h => h.2
  have hIcomp : (∫ B, (A (D B))⁻¹ ∂BM) = ∫ B, (A B)⁻¹ ∂BM := by
    rw [← integral_map_of_stronglyMeasurable hD.measurable hIm.stronglyMeasurable, hD.map_eq]
  have hRcomp : (∫ B, C (D B) / (A (D B)) ^ 2 ∂BM) =
      ∫ B, C B / (A B) ^ 2 ∂BM := by
    rw [← integral_map_of_stronglyMeasurable hD.measurable hRm.stronglyMeasurable, hD.map_eq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [integrable_congr hI, integrable_const_mul_iff
      (isUnit_iff_ne_zero.mpr (by positivity))]
    exact hD.integrable_comp hIm.aestronglyMeasurable
  · rw [integrable_congr hR, integrable_const_mul_iff
      (isUnit_iff_ne_zero.mpr (by positivity))]
    exact hD.integrable_comp hRm.aestronglyMeasurable
  · intro _
    rw [integral_congr_ae hI, integral_const_mul, hIcomp]
  · intro _
    rw [integral_congr_ae hR, integral_const_mul, hRcomp]

end KPZErgodicity.StationaryMean

end
