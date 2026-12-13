module

public import KPZErgodicity.Main.Green.StationaryMeanCalibrationTaylor
public import KPZErgodicity.Main.Green.StationaryMeanCalibrationWickTwo

@[expose] public section

/-! # Expected Brownian calibration ratio

Source: `SHE`, `lm:stat`, lane B repair item 2, and route B referee report,
§4. The original centered rate-one Brownian law is used throughout, with
one radius `1/128` and one deterministic cubic remainder constant.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZErgodicity.StationaryMean

private theorem ratio_density_nonneg (q x : ℝ) (hq : 0 < q) :
    0 ≤ calibrationDensity q x := by
  unfold calibrationDensity
  positivity

private theorem ratio_density_measurable (q : ℝ) : Measurable (calibrationDensity q) := by
  unfold calibrationDensity
  fun_prop

private theorem ratio_weight_integrable (q : ℝ) (hq : 0 < q) (f : ℝ → ℝ) :
    Integrable f (volume.withDensity (fun x => ENNReal.ofReal (calibrationDensity q x))) ↔
      Integrable (fun x => calibrationDensity q x * f x) := by
  simpa only [ENNReal.toReal_ofReal (ratio_density_nonneg q _ hq), smul_eq_mul] using
    (integrable_withDensity_iff_integrable_smul'
      (ratio_density_measurable q).ennreal_ofReal
      (ae_of_all volume fun _ => ENNReal.ofReal_lt_top) (g := f))

private theorem ratio_weight_integral (q : ℝ) (hq : 0 < q) (f : ℝ → ℝ) :
    (∫ x, f x ∂volume.withDensity (fun x => ENNReal.ofReal (calibrationDensity q x))) =
      ∫ x, calibrationDensity q x * f x := by
  simpa only [ENNReal.toReal_ofReal (ratio_density_nonneg q _ hq), smul_eq_mul] using
    (integral_withDensity_eq_integral_toReal_smul
      (ratio_density_measurable q).ennreal_ofReal
      (ae_of_all volume fun _ => ENNReal.ofReal_lt_top) f)

private theorem ratio_weight_probability (q : ℝ) (hq : 0 < q) :
    IsProbabilityMeasure
      (volume.withDensity (fun x => ENNReal.ofReal (calibrationDensity q x))) := by
  constructor
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (calibrationDensity_mass q hq).1
      (ae_of_all _ fun x => ratio_density_nonneg q x hq),
    (calibrationDensity_mass q hq).2, ENNReal.ofReal_one]

private theorem ratio_weight_half_moment (q : ℝ) (hq : 1 / 2 < q) :
    Integrable (fun x => Real.exp (|x| / 2))
      (volume.withDensity (fun x => ENNReal.ofReal (calibrationDensity q x))) := by
  have hq₀ : 0 < q := lt_trans (by norm_num) hq
  rw [ratio_weight_integrable q hq₀]
  have he (x : ℝ) : calibrationDensity q x * Real.exp (|x| / 2) =
      (q / (q - 1 / 2)) * calibrationDensity (q - 1 / 2) x := by
    unfold calibrationDensity
    rw [div_mul_eq_mul_div, mul_assoc q, ← Real.exp_add]
    have hx : -q * |x| + |x| / 2 = -(q - 1 / 2) * |x| := by ring
    rw [hx]
    field_simp [ne_of_gt (sub_pos.mpr hq), show q * 2 - 1 ≠ 0 by linarith only [hq]]
  simp_rw [he]
  exact (calibrationDensity_mass (q - 1 / 2) (sub_pos.mpr hq)).1.const_mul _

private theorem ratio_taylor_polynomial
    (A C : ℕ → ℝ → ℝ)
    (hA : ∀ x, |x| < 1 / 64 → ∀ j, j ≤ 2 → HasDerivAt (A j) (A (j + 1) x) x)
    (hC : ∀ x, |x| < 1 / 64 → ∀ j, j ≤ 2 → HasDerivAt (C j) (C (j + 1) x) x)
    (hp : ∀ x, |x| < 1 / 64 → 0 < A 0 x)
    (hA₀ : A 0 0 = 1) (hC₀ : C 0 0 = 1) (r : ℝ) :
    (∑ i : Fin 3, iteratedDeriv i.val (fun s => C 0 s / (A 0 s) ^ 2) 0 /
      (i.val.factorial : ℝ) * r ^ i.val) =
      1 + (C 1 0 - 2 * A 1 0) * r +
        (C 2 0 / 2 - 2 * (C 1 0 * A 1 0) + 3 * A 1 0 ^ 2 - A 2 0) * r ^ 2 := by
  -- Evaluate the actual derivatives before expanding the finite sum.
  have hj (i : Fin 3) :
      iteratedDeriv i.val (fun s => C 0 s / (A 0 s) ^ 2) 0 =
        calibrationRatioJet (fun j => A j 0) (fun j => C j 0) (A 0 0)⁻¹ i.castSucc :=
    calibration_ratio_iteratedDeriv A C hA hC hp 0 (by norm_num) i.castSucc
  simp_rw [hj, hA₀, inv_one]
  norm_num [Fin.sum_univ_succ, calibrationRatioJet, hC₀]
  ring

private theorem ratio_moment_measurable (q : ℝ) (j : ℕ) :
    Measurable (fun B : C(ℝ, ℝ) => ∫ x, calibrationDensity q x * B x ^ j) := by
  have hm : Measurable (fun v : C(ℝ, ℝ) × ℝ =>
      calibrationDensity q v.2 * v.1 v.2 ^ j) := by
    unfold calibrationDensity
    fun_prop
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

private theorem ratio_mass_measurable (q c r : ℝ) :
    Measurable (fun B : C(ℝ, ℝ) =>
      ∫ x, calibrationDensity q x * Real.exp (r * c * B x)) := by
  have hm : Measurable (fun v : C(ℝ, ℝ) × ℝ =>
      calibrationDensity q v.2 * Real.exp (r * c * v.1 v.2)) := by
    unfold calibrationDensity
    fun_prop
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

/-- On the original centered rate-one Brownian law, the expected calibration
ratio is `1 + r²/12` with a uniform cubic error on radius `1/128`.
Both positive spatial masses share one conull domain, and the ratio is
integrable at each parameter in that radius; `SHE`, `lm:stat`, lane B repair
item 2, and route B referee report, §4. -/
theorem brownian_calibration_expected_ratio_expansion
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0) :
    let A (B : C(ℝ, ℝ)) (r : ℝ) := ∫ x, calibrationDensity 1 x * Real.exp (r * B x)
    let N (B : C(ℝ, ℝ)) (r : ℝ) := ∫ x, calibrationDensity 2 x * Real.exp (r * 2 * B x)
    (∀ᵐ B ∂BM, ∀ r : ℝ, |r| ≤ 1 / 128 →
      Integrable (fun x => calibrationDensity 1 x * Real.exp (r * B x)) ∧
      Integrable (fun x => calibrationDensity 2 x * Real.exp (r * 2 * B x)) ∧
      0 < A B r ∧ 0 < N B r) ∧
    ∃ K : ℝ, 0 ≤ K ∧ ∀ r : ℝ, |r| ≤ 1 / 128 →
      Integrable (fun B => N B r / (A B r) ^ 2) BM ∧
      |(∫ B, N B r / (A B r) ^ 2 ∂BM) - (1 + (1 / 12) * r ^ 2)| ≤ K * |r| ^ 3 := by
  dsimp only
  -- The two exact spatial weights are probability measures with an exponential half-moment.
  let ν₁ := volume.withDensity (fun x => ENNReal.ofReal (calibrationDensity 1 x))
  let ν₂ := volume.withDensity (fun x => ENNReal.ofReal (calibrationDensity 2 x))
  let : IsProbabilityMeasure ν₁ := ratio_weight_probability 1 (by norm_num)
  let : IsProbabilityMeasure ν₂ := ratio_weight_probability 2 (by norm_num)
  obtain ⟨_, hLp₁, K₁, hK₁, hs₁⟩ := brownian_calibration_fixed_radius BM hBM
    ν₁ (ratio_weight_half_moment 1 (by norm_num))
  obtain ⟨_, hLp₂, K₂, hK₂, hs₂⟩ := brownian_calibration_fixed_radius BM hBM
    ν₂ (ratio_weight_half_moment 2 (by norm_num))
  let Z₁ := fun B : C(ℝ, ℝ) => ∫ x, Real.exp (|B x| / 16) ∂ν₁
  let Z₂ := fun B : C(ℝ, ℝ) => ∫ x, Real.exp (|B x| / 16) ∂ν₂
  let Z := fun B => 1 + Z₁ B + Z₂ B
  let K₀ := 1 + K₁ + K₂
  have hK : 1 ≤ K₀ := by dsimp [K₀]; linarith only [hK₁, hK₂]
  have hK₁' : K₁ ≤ K₀ := by dsimp [K₀]; linarith only [hK₂]
  have hK₂' : K₂ ≤ K₀ := by dsimp [K₀]; linarith only [hK₁]
  have hz₁ (B) : 0 ≤ Z₁ B := integral_nonneg fun _ => Real.exp_nonneg _
  have hz₂ (B) : 0 ≤ Z₂ B := integral_nonneg fun _ => Real.exp_nonneg _
  have hz (B) : 1 ≤ Z B := by dsimp [Z]; linarith only [hz₁ B, hz₂ B]
  have hz₁' (B) : Z₁ B ≤ Z B := by dsimp [Z]; linarith only [hz₂ B]
  have hz₂' (B) : Z₂ B ≤ Z B := by dsimp [Z]; linarith only [hz₁ B]
  have hLp : MemLp Z 16 BM := ((memLp_const (1 : ℝ)).add hLp₁).add hLp₂
  have hiZ : Integrable Z BM := hLp.integrable (by norm_num)
  have hiZ₃ : Integrable (fun B => Z B ^ 3) BM := by
    simpa only [Real.norm_of_nonneg (le_trans zero_le_one (hz _))] using
      (hLp.mono_exponent (by norm_num : (3 : ℝ≥0∞) ≤ 16)).integrable_norm_pow'
  have hiZ₉ : Integrable (fun B => Z B ^ 9) BM := by
    simpa only [Real.norm_of_nonneg (le_trans zero_le_one (hz _))] using
      (hLp.mono_exponent (by norm_num : (9 : ℝ≥0∞) ≤ 16)).integrable_norm_pow'
  let a := fun (B : C(ℝ, ℝ)) (j : ℕ) (r : ℝ) =>
    ∫ x, (1 * B x) ^ j * Real.exp (r * 1 * B x) ∂ν₁
  let c := fun (B : C(ℝ, ℝ)) (j : ℕ) (r : ℝ) =>
    ∫ x, (2 * B x) ^ j * Real.exp (r * 2 * B x) ∂ν₂
  let b₁ := fun B : C(ℝ, ℝ) => ∫ x, calibrationDensity 1 x * B x
  let b₂ := fun B : C(ℝ, ℝ) => ∫ x, calibrationDensity 1 x * B x ^ 2
  let c₁ := fun B : C(ℝ, ℝ) => ∫ x, calibrationDensity 2 x * B x
  let c₂ := fun B : C(ℝ, ℝ) => ∫ x, calibrationDensity 2 x * B x ^ 2
  let L := fun B => 2 * c₁ B - 2 * b₁ B
  let Q := fun B => 2 * c₂ B - 4 * (c₁ B * b₁ B) + 3 * b₁ B ^ 2 - b₂ B
  let R := fun B r => c B 0 r / (a B 0 r) ^ 2
  have ha (B) (r) : a B 0 r = ∫ x, calibrationDensity 1 x * Real.exp (r * B x) := by
    simp only [a, ν₁, ratio_weight_integral 1 (by norm_num), pow_zero, one_mul, mul_one]
  have hc (B) (r) : c B 0 r = ∫ x, calibrationDensity 2 x * Real.exp (r * 2 * B x) := by
    simp only [c, ν₂, ratio_weight_integral 2 (by norm_num), pow_zero, one_mul]
  have ha₀ (B) : a B 0 0 = 1 := by
    rw [ha]; simpa only [zero_mul, Real.exp_zero, mul_one] using
      (calibrationDensity_mass 1 (by norm_num)).2
  have hc₀ (B) : c B 0 0 = 1 := by
    rw [hc]; simpa only [zero_mul, Real.exp_zero, mul_one] using
      (calibrationDensity_mass 2 (by norm_num)).2
  have ha₁ (B) : a B 1 0 = b₁ B := by
    simp only [a, ν₁, ratio_weight_integral 1 (by norm_num), one_mul, pow_one,
      zero_mul, Real.exp_zero, mul_one, b₁]
  have ha₂ (B) : a B 2 0 = b₂ B := by
    simp only [a, ν₁, ratio_weight_integral 1 (by norm_num), one_mul,
      zero_mul, Real.exp_zero, mul_one, b₂]
  have hc₁ (B) : c B 1 0 = 2 * c₁ B := by
    simp only [c, ν₂, ratio_weight_integral 2 (by norm_num), pow_one,
      zero_mul, Real.exp_zero, mul_one, c₁, ← integral_const_mul]
    congr 1; funext x; ring
  have hc₂ (B) : c B 2 0 = 4 * c₂ B := by
    simp only [c, ν₂, ratio_weight_integral 2 (by norm_num), mul_pow,
      zero_mul, Real.exp_zero, mul_one, c₂, ← integral_const_mul]
    congr 1; funext x; ring
  -- Intersect the events before introducing any parameter or derivative order.
  have hpath : ∀ᵐ B ∂BM,
      (∀ r, |r| ≤ 1 / 128 →
        Integrable (fun x => calibrationDensity 1 x * Real.exp (r * B x)) ∧
        Integrable (fun x => calibrationDensity 2 x * Real.exp (r * 2 * B x)) ∧
        0 < a B 0 r ∧ 0 < c B 0 r) ∧
      |L B| ≤ 3 * K₀ * Z B ∧
      (∀ r, |r| ≤ 1 / 128 → |R B r| ≤ K₀ * Z B ^ 3) ∧
      (∀ r, |r| ≤ 1 / 128 →
        |R B r - (1 + L B * r + Q B * r ^ 2)| ≤
          (75 * K₀ ^ 4) * Z B ^ 9 * |r| ^ 3) := by
    filter_upwards [hs₁, hs₂] with B hB₁ hB₂
    obtain ⟨hba, hda⟩ := hB₁.2 1 (by norm_num) (by norm_num)
    obtain ⟨hbc, hdc⟩ := hB₂.2 2 (by norm_num) (by norm_num)
    have hda' : ∀ x, |x| < 1 / 64 → ∀ j, j ≤ 2 →
        HasDerivAt (a B j) (a B (j + 1) x) x :=
      fun x hx j hj => hda x hx j (by omega)
    have hdc' : ∀ x, |x| < 1 / 64 → ∀ j, j ≤ 2 →
        HasDerivAt (c B j) (c B (j + 1) x) x :=
      fun x hx j hj => hdc x hx j (by omega)
    have hba' : ∀ x, |x| < 1 / 64 → ∀ j, j ≤ 3 → |a B j x| ≤ K₀ * Z B := by
      intro x hx j hj
      exact ((hba x hx.le).1 j (by omega)).2.trans
        (mul_le_mul hK₁' (hz₁' B) (hz₁ B) (le_trans zero_le_one hK))
    have hbc' : ∀ x, |x| < 1 / 64 → ∀ j, j ≤ 3 → |c B j x| ≤ K₀ * Z B := by
      intro x hx j hj
      exact ((hbc x hx.le).1 j (by omega)).2.trans
        (mul_le_mul hK₂' (hz₂' B) (hz₂ B) (le_trans zero_le_one hK))
    have hp : ∀ x, |x| < 1 / 64 → 0 < a B 0 x ∧ (a B 0 x)⁻¹ ≤ Z B := by
      intro x hx
      exact ⟨(hba x hx.le).2.1, (hba x hx.le).2.2.trans (hz₁' B)⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro r hr
      have hr' : |r| ≤ 1 / 64 := hr.trans (by norm_num)
      have hai := (ratio_weight_integrable 1 (by norm_num) _).mp ((hba r hr').1 0 (by omega)).1
      have hci := (ratio_weight_integrable 2 (by norm_num) _).mp ((hbc r hr').1 0 (by omega)).1
      exact ⟨by simpa only [pow_zero, one_mul, mul_one] using hai,
        by simpa only [pow_zero, one_mul] using hci,
        (hba r hr').2.1, (hbc r hr').2.1⟩
    · have hlin : L B = c B 1 0 - 2 * a B 1 0 := by rw [ha₁, hc₁]
      rw [hlin]
      calc
        _ ≤ |c B 1 0| + 2 * |a B 1 0| := by
          simpa only [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] using
            abs_sub (c B 1 0) (2 * a B 1 0)
        _ ≤ K₀ * Z B + 2 * (K₀ * Z B) :=
          add_le_add (hbc' 0 (by norm_num) 1 (by omega))
            (mul_le_mul_of_nonneg_left (hba' 0 (by norm_num) 1 (by omega)) (by norm_num))
        _ = _ := by ring
    · intro r hr
      have hr' : |r| < 1 / 64 := lt_of_le_of_lt hr (by norm_num)
      have hi : |(a B 0 r)⁻¹| ≤ Z B := by
        rw [abs_of_pos (inv_pos.mpr (hp r hr').1)]
        exact (hp r hr').2
      dsimp only [R]
      rw [div_eq_mul_inv, ← inv_pow, abs_mul, abs_pow]
      calc
        _ ≤ (K₀ * Z B) * (Z B) ^ 2 :=
          mul_le_mul (hbc' r hr' 0 (by omega))
            (pow_le_pow_left₀ (abs_nonneg _) hi 2) (by positivity)
            (mul_nonneg (le_trans zero_le_one hK) (le_trans zero_le_one (hz B)))
        _ = _ := by ring
    · intro r hr
      have ht := calibration_ratio_taylor_bound (a B) (c B) K₀ (Z B) hK (hz B)
        hda' hdc' hba' hbc' hp r hr
      rw [ratio_taylor_polynomial (a B) (c B) hda' hdc' (fun x hx => (hp x hx).1)
        (ha₀ B) (hc₀ B) r, ha₁, ha₂, hc₁, hc₂] at ht
      have hpoly : 1 + (2 * c₁ B - 2 * b₁ B) * r +
          (4 * c₂ B / 2 - 2 * (2 * c₁ B * b₁ B) + 3 * b₁ B ^ 2 - b₂ B) * r ^ 2 =
          1 + L B * r + Q B * r ^ 2 := by dsimp [L, Q]; ring
      rw [hpoly] at ht
      exact ht
  have hspace := hpath.mono fun B hB r hr => by
    simpa only [ha, hc] using hB.1 r hr
  refine ⟨hspace, ?_⟩
  -- Oddness is applied to the literal linear coefficient on the original law.
  have hmL : Measurable L := by
    have hmb : Measurable b₁ := by
      simpa only [b₁, pow_one] using ratio_moment_measurable 1 1
    have hmc : Measurable c₁ := by
      simpa only [c₁, pow_one] using ratio_moment_measurable 2 1
    exact (hmc.const_mul 2).sub (hmb.const_mul 2)
  have hiL : Integrable L BM := (hiZ.const_mul (3 * K₀)).mono' hmL.aestronglyMeasurable
    (hpath.mono fun _ hB => by simpa only [Real.norm_eq_abs, mul_assoc] using hB.2.1)
  have hodd (B : C(ℝ, ℝ)) : L (-B) = -L B := by
    simp only [L, c₁, b₁, ContinuousMap.neg_apply, mul_neg, integral_neg]
    ring
  have heL : (∫ B, L B ∂BM) = 0 := by
    have he := ((brownian_calibration_neg_identDistrib BM hBM).comp hmL).integral_eq
    change (∫ B, L (-B) ∂BM) = ∫ B, L B ∂BM at he
    simp_rw [hodd, integral_neg] at he
    linarith only [he]
  obtain ⟨hiQ, heQ⟩ := brownian_calibration_ratio_second_coefficient BM hBM
  change Integrable Q BM at hiQ
  change (∫ B, Q B ∂BM) = 1 / 12 at heQ
  refine ⟨(75 * K₀ ^ 4) * (∫ B, Z B ^ 9 ∂BM),
    mul_nonneg (by positivity) (integral_nonneg fun B => pow_nonneg
      (le_trans zero_le_one (hz B)) _), ?_⟩
  intro r hr
  have hmR : Measurable (fun B => R B r) := by
    dsimp only [R]
    simp_rw [ha, hc]
    have hma : Measurable (fun B : C(ℝ, ℝ) =>
        ∫ x, calibrationDensity 1 x * Real.exp (r * B x)) := by
      simpa only [mul_one] using ratio_mass_measurable 1 1 r
    exact (ratio_mass_measurable 2 2 r).div
      (hma.pow_const 2)
  -- Establish ratio integrability before subtracting the integrable polynomial.
  have hiR : Integrable (fun B => R B r) BM :=
    (hiZ₃.const_mul K₀).mono' hmR.aestronglyMeasurable
      (hpath.mono fun _ hB => by simpa only [Real.norm_eq_abs] using hB.2.2.1 r hr)
  have hiP₁ : Integrable (fun B => 1 + L B * r) BM :=
    (integrable_const 1).add (hiL.mul_const r)
  have hiP : Integrable (fun B => 1 + L B * r + Q B * r ^ 2) BM :=
    hiP₁.add (hiQ.mul_const (r ^ 2))
  have heP : (∫ B, 1 + L B * r + Q B * r ^ 2 ∂BM) = 1 + (1 / 12) * r ^ 2 := by
    rw [integral_add hiP₁ (hiQ.mul_const (r ^ 2)),
      integral_add (integrable_const 1) (hiL.mul_const r), integral_const,
      integral_mul_const, integral_mul_const, heL, heQ]
    simp only [probReal_univ, smul_eq_mul, one_mul, zero_mul, add_zero]
  have herr : |(∫ B, R B r ∂BM) - (1 + (1 / 12) * r ^ 2)| ≤
      ((75 * K₀ ^ 4) * (∫ B, Z B ^ 9 ∂BM)) * |r| ^ 3 := by
    rw [← heP, ← integral_sub hiR hiP, ← Real.norm_eq_abs]
    calc
      _ ≤ ∫ B, ‖R B r - (1 + L B * r + Q B * r ^ 2)‖ ∂BM :=
        norm_integral_le_integral_norm _
      _ ≤ ∫ B, (75 * K₀ ^ 4) * Z B ^ 9 * |r| ^ 3 ∂BM := by
        apply integral_mono_ae (hiR.sub hiP).norm
          ((hiZ₉.const_mul (75 * K₀ ^ 4)).mul_const (|r| ^ 3))
        exact hpath.mono fun _ hB => by
          simpa only [Real.norm_eq_abs, Pi.sub_apply] using hB.2.2.2 r hr
      _ = _ := by rw [integral_mul_const, integral_const_mul]
  simpa only [R, ha, hc] using And.intro hiR herr

end KPZErgodicity.StationaryMean

end
