module

public import KPZErgodicity.Main.Green.StationaryMeanCalibrationQuartic
public import KPZErgodicity.Main.Green.StationaryMeanCalibrationWickTwo

@[expose] public section

/-! # Expected Brownian calibration reciprocal

Source: `SHE`, `lm:stat`, lane B repair item 2, and route B referee report,
§4. The original centered rate-one Brownian law has a fourth-order
reciprocal expansion on one fixed radius, with a fifth-order error.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZErgodicity.StationaryMean

private theorem reciprocal_density_nonneg (x : ℝ) : 0 ≤ calibrationDensity 1 x := by
  unfold calibrationDensity
  positivity

private theorem reciprocal_density_measurable : Measurable (calibrationDensity 1) := by
  unfold calibrationDensity
  fun_prop

private theorem reciprocal_weight_integrable (f : ℝ → ℝ) :
    Integrable f (volume.withDensity (fun x => ENNReal.ofReal (calibrationDensity 1 x))) ↔
      Integrable (fun x => calibrationDensity 1 x * f x) := by
  simpa only [ENNReal.toReal_ofReal (reciprocal_density_nonneg _), smul_eq_mul] using
    (integrable_withDensity_iff_integrable_smul'
      reciprocal_density_measurable.ennreal_ofReal
      (ae_of_all volume fun _ => ENNReal.ofReal_lt_top) (g := f))

private theorem reciprocal_weight_integral (f : ℝ → ℝ) :
    (∫ x, f x ∂volume.withDensity (fun x => ENNReal.ofReal (calibrationDensity 1 x))) =
      ∫ x, calibrationDensity 1 x * f x := by
  simpa only [ENNReal.toReal_ofReal (reciprocal_density_nonneg _), smul_eq_mul] using
    (integral_withDensity_eq_integral_toReal_smul
      reciprocal_density_measurable.ennreal_ofReal
      (ae_of_all volume fun _ => ENNReal.ofReal_lt_top) f)

private theorem reciprocal_weight_probability :
    IsProbabilityMeasure
      (volume.withDensity (fun x => ENNReal.ofReal (calibrationDensity 1 x))) := by
  constructor
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (calibrationDensity_mass 1 (by norm_num)).1
      (ae_of_all _ reciprocal_density_nonneg),
    (calibrationDensity_mass 1 (by norm_num)).2, ENNReal.ofReal_one]

private theorem reciprocal_weight_half_moment :
    Integrable (fun x => Real.exp (|x| / 2))
      (volume.withDensity (fun x => ENNReal.ofReal (calibrationDensity 1 x))) := by
  rw [reciprocal_weight_integrable]
  have he (x : ℝ) : calibrationDensity 1 x * Real.exp (|x| / 2) =
      2 * calibrationDensity (1 / 2) x := by
    unfold calibrationDensity
    rw [div_mul_eq_mul_div, mul_assoc (1 : ℝ), ← Real.exp_add]
    have hx : -(1 : ℝ) * |x| + |x| / 2 = -(1 / 2 : ℝ) * |x| := by ring
    rw [hx]
    ring
  simp_rw [he]
  exact (calibrationDensity_mass (1 / 2) (by norm_num)).1.const_mul 2

private theorem reciprocal_moment_measurable (j : ℕ) :
    Measurable (fun B : C(ℝ, ℝ) => ∫ x, calibrationDensity 1 x * B x ^ j) := by
  have hm : Measurable (fun v : C(ℝ, ℝ) × ℝ =>
      calibrationDensity 1 v.2 * v.1 v.2 ^ j) := by
    unfold calibrationDensity
    fun_prop
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

private theorem reciprocal_mass_measurable (r : ℝ) :
    Measurable (fun B : C(ℝ, ℝ) =>
      ∫ x, calibrationDensity 1 x * Real.exp (r * B x)) := by
  have hm : Measurable (fun v : C(ℝ, ℝ) × ℝ =>
      calibrationDensity 1 v.2 * Real.exp (r * v.1 v.2)) := by
    unfold calibrationDensity
    fun_prop
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

private theorem reciprocal_taylor_polynomial
    (A : ℕ → ℝ → ℝ) (b : ℕ → ℝ) (T : ℝ)
    (hA : ∀ x, |x| < 1 / 64 → ∀ j, j ≤ 4 → HasDerivAt (A j) (A (j + 1) x) x)
    (hp : ∀ x, |x| < 1 / 64 → 0 < A 0 x)
    (hA₀ : A 0 0 = 1) (hb : ∀ j, A j 0 = b j)
    (hfour : calibrationReciprocalJet b 1 4 / 24 = T) (r : ℝ) :
    (∑ i : Fin 5, iteratedDeriv i.val (fun s => (A 0 s)⁻¹) 0 /
      (i.val.factorial : ℝ) * r ^ i.val) =
      1 + (-b 1) * r + (b 1 ^ 2 - b 2 / 2) * r ^ 2 +
        (-b 1 ^ 3 + b 1 * b 2 - b 3 / 6) * r ^ 3 + T * r ^ 4 := by
  -- Evaluate actual derivatives, retaining the accepted fourth jet identity.
  have hj (i : Fin 5) :
      iteratedDeriv i.val (fun s => (A 0 s)⁻¹) 0 =
        calibrationReciprocalJet b 1 i.castSucc := by
    have hi := calibration_reciprocal_iteratedDeriv A hA hp 0 (by norm_num) i.castSucc
    rw [hA₀, inv_one] at hi
    simpa only [Fin.val_castSucc, hb] using hi
  have hc (i : Fin 5) : calibrationReciprocalJet b 1 i.castSucc /
      (i.val.factorial : ℝ) =
      ![1, -b 1, b 1 ^ 2 - b 2 / 2,
        -b 1 ^ 3 + b 1 * b 2 - b 3 / 6, T] i := by
    fin_cases i
    · norm_num [calibrationReciprocalJet]
    · norm_num [calibrationReciprocalJet]
    · norm_num [calibrationReciprocalJet]; ring
    · norm_num [calibrationReciprocalJet]; ring
    · convert hfour using 1 <;> norm_num
  simp_rw [hj, hc]
  norm_num [Fin.sum_univ_succ]
  ring

/-- The expected reciprocal calibration mass equals `1 - r²/4 + r⁴/16`
with a uniform fifth-order error on radius `1/128`. The literal spatial
mass stays integrable and positive on one conull domain; `SHE`, `lm:stat`,
lane B repair item 2, route B referee report, §4. -/
theorem brownian_calibration_expected_reciprocal_expansion
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0) :
    let A (B : C(ℝ, ℝ)) (r : ℝ) := ∫ x, calibrationDensity 1 x * Real.exp (r * B x)
    (∀ᵐ B ∂BM, ∀ r : ℝ, |r| ≤ 1 / 128 →
      Integrable (fun x => calibrationDensity 1 x * Real.exp (r * B x)) ∧ 0 < A B r) ∧
    ∃ K : ℝ, 0 ≤ K ∧ ∀ r : ℝ, |r| ≤ 1 / 128 →
      Integrable (fun B => (A B r)⁻¹) BM ∧
      |(∫ B, (A B r)⁻¹ ∂BM) - (1 - (1 / 4) * r ^ 2 + (1 / 16) * r ^ 4)| ≤
        K * |r| ^ 5 := by
  dsimp only
  -- Convert the literal rate-one weight to a probability with a half-moment.
  let ν := volume.withDensity (fun x => ENNReal.ofReal (calibrationDensity 1 x))
  let : IsProbabilityMeasure ν := reciprocal_weight_probability
  obtain ⟨_, hLp₀, K, hK₀, hs⟩ := brownian_calibration_fixed_radius BM hBM
    ν reciprocal_weight_half_moment
  let Z₀ := fun B : C(ℝ, ℝ) => ∫ x, Real.exp (|B x| / 16) ∂ν
  let Z := fun B => 1 + Z₀ B
  let K₀ := 1 + K
  have hK : 1 ≤ K₀ := by dsimp [K₀]; linarith only [hK₀]
  have hK' : K ≤ K₀ := by dsimp [K₀]; linarith only
  have hz₀ (B) : 0 ≤ Z₀ B := integral_nonneg fun _ => Real.exp_nonneg _
  have hz (B) : 1 ≤ Z B := by dsimp [Z]; linarith only [hz₀ B]
  have hz' (B) : Z₀ B ≤ Z B := by dsimp [Z]; linarith only
  have hLp : MemLp Z 16 BM := (memLp_const (1 : ℝ)).add hLp₀
  have hiZ : Integrable Z BM := hLp.integrable (by norm_num)
  have hiZ₂ : Integrable (fun B => Z B ^ 2) BM := by
    simpa only [Real.norm_of_nonneg (le_trans zero_le_one (hz _))] using
      (hLp.mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 16)).integrable_norm_pow'
  have hiZ₃ : Integrable (fun B => Z B ^ 3) BM := by
    simpa only [Real.norm_of_nonneg (le_trans zero_le_one (hz _))] using
      (hLp.mono_exponent (by norm_num : (3 : ℝ≥0∞) ≤ 16)).integrable_norm_pow'
  have hiZ₁₁ : Integrable (fun B => Z B ^ 11) BM := by
    simpa only [Real.norm_of_nonneg (le_trans zero_le_one (hz _))] using
      (hLp.mono_exponent (by norm_num : (11 : ℝ≥0∞) ≤ 16)).integrable_norm_pow'
  let a := fun (B : C(ℝ, ℝ)) (j : ℕ) (r : ℝ) =>
    ∫ x, (1 * B x) ^ j * Real.exp (r * 1 * B x) ∂ν
  let b := fun (B : C(ℝ, ℝ)) (j : ℕ) => ∫ x, calibrationDensity 1 x * B x ^ j
  let L := fun B => -b B 1
  let Q := fun B => b B 1 ^ 2 - b B 2 / 2
  let O := fun B => -b B 1 ^ 3 + b B 1 * b B 2 - b B 3 / 6
  let T := fun B => b B 1 ^ 4 - 3 * (b B 1 ^ 2 * b B 2) / 2 +
    (b B 1 * b B 3) / 3 + b B 2 ^ 2 / 4 - b B 4 / 24
  let R := fun B r => (a B 0 r)⁻¹
  have ha (B) (r) : a B 0 r = ∫ x, calibrationDensity 1 x * Real.exp (r * B x) := by
    simp only [a, ν, reciprocal_weight_integral, pow_zero, one_mul, mul_one]
  have ha₀ (B) : a B 0 0 = 1 := by
    rw [ha]; simpa only [zero_mul, Real.exp_zero, mul_one] using
      (calibrationDensity_mass 1 (by norm_num)).2
  have hab (B) (j) : a B j 0 = b B j := by
    simp only [a, b, ν, reciprocal_weight_integral, one_mul, zero_mul,
      Real.exp_zero, mul_one]
  obtain ⟨hfour, hiT, heT⟩ := brownian_calibration_reciprocal_fourth_coefficient BM hBM
  change Integrable T BM at hiT
  change (∫ B, T B ∂BM) = 1 / 16 at heT
  -- Keep all pathwise bounds on one event before quantifying over r.
  have hpath : ∀ᵐ B ∂BM,
      (∀ r, |r| ≤ 1 / 128 →
        Integrable (fun x => calibrationDensity 1 x * Real.exp (r * B x)) ∧
        0 < a B 0 r) ∧
      (∀ j, j ≤ 3 → |b B j| ≤ K₀ * Z B) ∧
      (∀ r, |r| ≤ 1 / 128 → |R B r| ≤ Z B) ∧
      (∀ r, |r| ≤ 1 / 128 →
        |R B r - (1 + L B * r + Q B * r ^ 2 + O B * r ^ 3 + T B * r ^ 4)| ≤
          (541 * K₀ ^ 5) * Z B ^ 11 * |r| ^ 5) := by
    filter_upwards [hs] with B hB
    obtain ⟨hba, hda⟩ := hB.2 1 (by norm_num) (by norm_num)
    have hba' : ∀ x, |x| < 1 / 64 → ∀ j, j ≤ 5 → |a B j x| ≤ K₀ * Z B := by
      intro x hx j hj
      exact ((hba x hx.le).1 j hj).2.trans
        (mul_le_mul hK' (hz' B) (hz₀ B) (le_trans zero_le_one hK))
    have hp : ∀ x, |x| < 1 / 64 → 0 < a B 0 x ∧ (a B 0 x)⁻¹ ≤ Z B := by
      intro x hx
      exact ⟨(hba x hx.le).2.1, (hba x hx.le).2.2.trans (hz' B)⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro r hr
      have hr' : |r| ≤ 1 / 64 := hr.trans (by norm_num)
      have hai := (reciprocal_weight_integrable _).mp ((hba r hr').1 0 (by omega)).1
      exact ⟨by simpa only [pow_zero, one_mul, mul_one] using hai, (hba r hr').2.1⟩
    · intro j hj
      rw [← hab]
      exact hba' 0 (by norm_num) j (by omega)
    · intro r hr
      dsimp only [R]
      rw [abs_of_pos (inv_pos.mpr (hp r (lt_of_le_of_lt hr (by norm_num))).1)]
      exact (hp r (lt_of_le_of_lt hr (by norm_num))).2
    · intro r hr
      have ht := calibration_reciprocal_taylor_bound (a B) K₀ (Z B) hK (hz B)
        hda hba' hp r hr
      rw [reciprocal_taylor_polynomial (a B) (b B) (T B) hda
        (fun x hx => (hp x hx).1) (ha₀ B) (hab B) (hfour B) r] at ht
      exact ht
  have hspace := hpath.mono fun B hB r hr => by
    simpa only [ha] using hB.1 r hr
  refine ⟨hspace, ?_⟩
  -- The odd coefficients are measurable and integrable polynomials of moments.
  have hmb (j) : Measurable (fun B => b B j) := reciprocal_moment_measurable j
  have hmL : Measurable L := (hmb 1).neg
  have hmO : Measurable O :=
    (((hmb 1).pow_const 3).neg.add ((hmb 1).mul (hmb 2))).sub ((hmb 3).div_const 6)
  have hiL : Integrable L BM := (hiZ.const_mul K₀).mono' hmL.aestronglyMeasurable
    (hpath.mono fun B hB => by
      simpa only [L, Real.norm_eq_abs, abs_neg] using hB.2.1 1 (by omega))
  have hiDom : Integrable (fun B => K₀ ^ 3 * Z B ^ 3 + K₀ ^ 2 * Z B ^ 2 +
      K₀ * Z B / 6) BM :=
    ((hiZ₃.const_mul (K₀ ^ 3)).add (hiZ₂.const_mul (K₀ ^ 2))).add
      ((hiZ.const_mul K₀).div_const 6)
  have hiO : Integrable O BM := hiDom.mono' hmO.aestronglyMeasurable (by
    filter_upwards [hpath] with B hB
    rw [Real.norm_eq_abs]
    have hb₁ := hB.2.1 1 (by omega)
    have hb₂ := hB.2.1 2 (by omega)
    have hb₃ := hB.2.1 3 (by omega)
    calc
      |O B| ≤ |b B 1| ^ 3 + |b B 1| * |b B 2| + |b B 3| / 6 := by
        dsimp only [O]
        calc
          _ ≤ |-b B 1 ^ 3 + b B 1 * b B 2| + |b B 3 / 6| := abs_sub _ _
          _ ≤ |-b B 1 ^ 3| + |b B 1 * b B 2| + |b B 3 / 6| :=
            add_le_add (abs_add_le _ _) le_rfl
          _ = _ := by rw [abs_neg, abs_pow, abs_mul, abs_div]; norm_num
      _ ≤ (K₀ * Z B) ^ 3 + (K₀ * Z B) * (K₀ * Z B) + (K₀ * Z B) / 6 := by
        gcongr
      _ = K₀ ^ 3 * Z B ^ 3 + K₀ ^ 2 * Z B ^ 2 + K₀ * Z B / 6 := by ring)
  -- Negating the continuous path negates precisely the odd moments.
  have hbneg (B : C(ℝ, ℝ)) (j : ℕ) : b (-B) j = (-1 : ℝ) ^ j * b B j := by
    dsimp only [b]
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with x
    simp only [ContinuousMap.neg_apply]
    rw [neg_pow]
    ring
  have hoddL (B : C(ℝ, ℝ)) : L (-B) = -L B := by
    dsimp only [L]; rw [hbneg]; norm_num
  have hoddO (B : C(ℝ, ℝ)) : O (-B) = -O B := by
    dsimp only [O]; rw [hbneg, hbneg, hbneg]; norm_num; ring
  have heL : (∫ B, L B ∂BM) = 0 := by
    have he := ((brownian_calibration_neg_identDistrib BM hBM).comp hmL).integral_eq
    change (∫ B, L (-B) ∂BM) = ∫ B, L B ∂BM at he
    simp_rw [hoddL, integral_neg] at he
    linarith only [he]
  have heO : (∫ B, O B ∂BM) = 0 := by
    have he := ((brownian_calibration_neg_identDistrib BM hBM).comp hmO).integral_eq
    change (∫ B, O (-B) ∂BM) = ∫ B, O B ∂BM at he
    simp_rw [hoddO, integral_neg] at he
    linarith only [he]
  have hiQ : Integrable Q BM := by
    simpa only [Q, b, pow_one] using
      (brownian_calibration_reciprocal_second_coefficient BM hBM).1
  have heQ : (∫ B, Q B ∂BM) = -1 / 4 := by
    simpa only [Q, b, pow_one] using
      (brownian_calibration_reciprocal_second_coefficient BM hBM).2
  refine ⟨(541 * K₀ ^ 5) * (∫ B, Z B ^ 11 ∂BM),
    mul_nonneg (by positivity) (integral_nonneg fun B => pow_nonneg
      (le_trans zero_le_one (hz B)) _), ?_⟩
  intro r hr
  have hmR : Measurable (fun B => R B r) := by
    dsimp only [R]
    simp_rw [ha]
    exact (reciprocal_mass_measurable r).inv
  -- First prove reciprocal integrability using its positive inverse bound.
  have hiR : Integrable (fun B => R B r) BM :=
    hiZ.mono' hmR.aestronglyMeasurable
      (hpath.mono fun _ hB => by simpa only [Real.norm_eq_abs] using hB.2.2.1 r hr)
  have hiP₁ : Integrable (fun B => 1 + L B * r) BM :=
    (integrable_const 1).add (hiL.mul_const r)
  have hiP₂ : Integrable (fun B => 1 + L B * r + Q B * r ^ 2) BM :=
    hiP₁.add (hiQ.mul_const (r ^ 2))
  have hiP₃ : Integrable (fun B => 1 + L B * r + Q B * r ^ 2 + O B * r ^ 3) BM :=
    hiP₂.add (hiO.mul_const (r ^ 3))
  have hiP : Integrable
      (fun B => 1 + L B * r + Q B * r ^ 2 + O B * r ^ 3 + T B * r ^ 4) BM :=
    hiP₃.add (hiT.mul_const (r ^ 4))
  have heP : (∫ B, 1 + L B * r + Q B * r ^ 2 + O B * r ^ 3 + T B * r ^ 4 ∂BM) =
      1 - (1 / 4) * r ^ 2 + (1 / 16) * r ^ 4 := by
    rw [integral_add hiP₃ (hiT.mul_const (r ^ 4)),
      integral_add hiP₂ (hiO.mul_const (r ^ 3)),
      integral_add hiP₁ (hiQ.mul_const (r ^ 2)),
      integral_add (integrable_const 1) (hiL.mul_const r), integral_const,
      integral_mul_const, integral_mul_const, integral_mul_const, integral_mul_const,
      heL, heQ, heO, heT]
    simp only [probReal_univ, smul_eq_mul, one_mul, zero_mul, add_zero]
    ring
  -- Integrate the uniform pathwise fifth-order Taylor error.
  have herr : |(∫ B, R B r ∂BM) - (1 - (1 / 4) * r ^ 2 + (1 / 16) * r ^ 4)| ≤
      ((541 * K₀ ^ 5) * (∫ B, Z B ^ 11 ∂BM)) * |r| ^ 5 := by
    rw [← heP, ← integral_sub hiR hiP, ← Real.norm_eq_abs]
    calc
      _ ≤ ∫ B, ‖R B r -
          (1 + L B * r + Q B * r ^ 2 + O B * r ^ 3 + T B * r ^ 4)‖ ∂BM :=
        norm_integral_le_integral_norm _
      _ ≤ ∫ B, (541 * K₀ ^ 5) * Z B ^ 11 * |r| ^ 5 ∂BM := by
        apply integral_mono_ae (hiR.sub hiP).norm
          ((hiZ₁₁.const_mul (541 * K₀ ^ 5)).mul_const (|r| ^ 5))
        exact hpath.mono fun _ hB => by
          simpa only [Real.norm_eq_abs, Pi.sub_apply] using hB.2.2.2 r hr
      _ = _ := by rw [integral_mul_const, integral_const_mul]
  simpa only [R, ha] using And.intro hiR herr

end KPZErgodicity.StationaryMean

end
