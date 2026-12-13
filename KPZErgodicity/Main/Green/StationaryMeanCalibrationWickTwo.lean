module

public import KPZErgodicity.Main.Green.StationaryMeanCalibrationCovariance
public import PathLaws.Brownian.DriftedLawsAux
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

/-! # Quadratic Brownian moments for stationary calibration

Source: `SHE`, `lm:stat`, lane B repair 2, and the route B referee report,
§4, Wick calculation. The coefficients below are literal spatial moments,
without factorial normalization.
-/

open MeasureTheory ProbabilityTheory

namespace KPZErgodicity.StationaryMean

private theorem density_nonneg (q x : ℝ) (hq : 0 < q) :
    0 ≤ calibrationDensity q x := by
  unfold calibrationDensity
  positivity

private theorem eval_product
    (BM : Measure C(ℝ, ℝ))
    (hb : PathLaws.IsTwoSidedBrownianReal (fun B => B) BM) (x y : ℝ) :
    Integrable (fun B : C(ℝ, ℝ) => B x * B y) BM ∧
      (∫ B : C(ℝ, ℝ), B x * B y ∂BM) =
        PathLaws.twoSidedBrownianCovariance x y := by
  exact (hb.finite_dimensional_laws_provider
    (fun i : Bool => if i then x else y)).2.2 true false

private theorem eval_square
    (BM : Measure C(ℝ, ℝ))
    (hb : PathLaws.IsTwoSidedBrownianReal (fun B => B) BM) (x : ℝ) :
    Integrable (fun B : C(ℝ, ℝ) => B x ^ 2) BM ∧
      (∫ B : C(ℝ, ℝ), B x ^ 2 ∂BM) = |x| := by
  simpa only [← pow_two, PathLaws.twoSidedBrownianCovariance, sub_self,
    abs_zero, sub_zero, add_self_div_two] using eval_product BM hb x x

private theorem weighted_square_full
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hb : PathLaws.IsTwoSidedBrownianReal (fun B => B) BM)
    (q : ℝ) (hq : 0 < q) :
    Integrable (fun v : C(ℝ, ℝ) × ℝ => calibrationDensity q v.2 * v.1 v.2 ^ 2)
      (BM.prod volume) := by
  -- Weighted Tonelli: the diagonal covariance is the absolute spatial coordinate.
  have hm : Measurable (fun v : C(ℝ, ℝ) × ℝ =>
      calibrationDensity q v.2 * v.1 v.2 ^ 2) := by
    unfold calibrationDensity
    fun_prop
  apply (integrable_prod_iff' hm.aestronglyMeasurable).mpr
  refine ⟨ae_of_all _ fun x =>
    (eval_square BM hb x).1.const_mul (calibrationDensity q x), ?_⟩
  have he (x : ℝ) :
      (∫ B : C(ℝ, ℝ), ‖calibrationDensity q x * B x ^ 2‖ ∂BM) =
        calibrationDensity q x * |x| := by
    simp only [Real.norm_of_nonneg (mul_nonneg (density_nonneg q x hq) (sq_nonneg _)),
      integral_const_mul, (eval_square BM hb x).2]
  simpa only [he] using (calibrationDensity_abs_moment q hq).1

private theorem weighted_linear_full
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hb : PathLaws.IsTwoSidedBrownianReal (fun B => B) BM)
    (q : ℝ) (hq : 0 < q) :
    Integrable (fun v : C(ℝ, ℝ) × ℝ => calibrationDensity q v.2 * v.1 v.2)
      (BM.prod volume) := by
  -- The first moment is dominated by the mass and the second moment.
  have hmass := (calibrationDensity_mass q hq).1.comp_snd BM
  apply (hmass.add (weighted_square_full BM hb q hq)).mono' (by
    unfold calibrationDensity
    fun_prop)
  filter_upwards [] with v
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (density_nonneg q v.2 hq)]
  have hz : |v.1 v.2| ≤ 1 + v.1 v.2 ^ 2 := by
    nlinarith only [sq_nonneg (|v.1 v.2| - 1), sq_abs (v.1 v.2)]
  dsimp only [Pi.add_apply]
  nlinarith only [mul_le_mul_of_nonneg_left hz (density_nonneg q v.2 hq)]

private theorem weighted_square_expectation
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hb : PathLaws.IsTwoSidedBrownianReal (fun B => B) BM)
    (q : ℝ) (hq : 0 < q) :
    (∀ᵐ B ∂BM, Integrable (fun x => calibrationDensity q x * B x ^ 2)) ∧
    Integrable (fun B : C(ℝ, ℝ) => ∫ x, calibrationDensity q x * B x ^ 2) BM ∧
      (∫ B : C(ℝ, ℝ), (∫ x, calibrationDensity q x * B x ^ 2) ∂BM) = q⁻¹ := by
  have hi := weighted_square_full BM hb q hq
  refine ⟨hi.prod_right_ae, hi.integral_prod_left, ?_⟩
  -- Fubini is used only after joint absolute integrability has been established.
  rw [integral_integral_swap hi]
  simp only [integral_const_mul, (eval_square BM hb _).2]
  exact (calibrationDensity_abs_moment q hq).2

private theorem abs_product_expectation_le
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hb : PathLaws.IsTwoSidedBrownianReal (fun B => B) BM) (y x : ℝ) :
    Integrable (fun B : C(ℝ, ℝ) => ‖B y * B x‖) BM ∧
    (∫ B : C(ℝ, ℝ), ‖B y * B x‖ ∂BM) ≤ (|y| + |x|) / 2 := by
  -- The arithmetic mean of the two squares controls the absolute product.
  have hy := (eval_square BM hb y).1
  have hx := (eval_square BM hb x).1
  refine ⟨(eval_product BM hb y x).1.norm, ?_⟩
  calc
    _ ≤ ∫ B : C(ℝ, ℝ), (B y ^ 2 + B x ^ 2) / 2 ∂BM := by
      apply integral_mono (eval_product BM hb y x).1.norm ((hy.add hx).div_const 2)
      intro B
      change ‖B y * B x‖ ≤ (B y ^ 2 + B x ^ 2) / 2
      rw [Real.norm_eq_abs, abs_mul]
      nlinarith only [sq_nonneg (|B y| - |B x|), sq_abs (B y), sq_abs (B x)]
    _ = _ := by
      rw [integral_div, integral_add hy hx,
        (eval_square BM hb y).2, (eval_square BM hb x).2]

private theorem weighted_product_full
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hb : PathLaws.IsTwoSidedBrownianReal (fun B => B) BM)
    (q : ℝ) (hq : 0 < q) :
    Integrable (fun v : C(ℝ, ℝ) × (ℝ × ℝ) =>
      calibrationDensity q v.2.1 * calibrationDensity 1 v.2.2 *
        (v.1 v.2.1 * v.1 v.2.2)) (BM.prod (volume.prod volume)) := by
  have hm : Measurable (fun v : C(ℝ, ℝ) × (ℝ × ℝ) =>
      calibrationDensity q v.2.1 * calibrationDensity 1 v.2.2 *
        (v.1 v.2.1 * v.1 v.2.2)) := by
    unfold calibrationDensity
    fun_prop
  -- Tonelli on the absolute product, with both spatial first moments finite.
  have hdom : Integrable (fun z : ℝ × ℝ =>
      ((calibrationDensity q z.1 * |z.1|) * calibrationDensity 1 z.2 +
        calibrationDensity q z.1 * (calibrationDensity 1 z.2 * |z.2|)) / 2)
      (volume.prod volume) :=
    (((calibrationDensity_abs_moment q hq).1.mul_prod
      (calibrationDensity_mass 1 (by norm_num)).1).add
      ((calibrationDensity_mass q hq).1.mul_prod
        (calibrationDensity_abs_moment 1 (by norm_num)).1)).div_const 2
  apply (integrable_prod_iff' hm.aestronglyMeasurable).mpr
  refine ⟨ae_of_all _ fun z => (eval_product BM hb z.1 z.2).1.const_mul
    (calibrationDensity q z.1 * calibrationDensity 1 z.2), ?_⟩
  apply hdom.mono' hm.stronglyMeasurable.norm.integral_prod_left'.aestronglyMeasurable
  filter_upwards [] with z
  have hw : 0 ≤ calibrationDensity q z.1 * calibrationDensity 1 z.2 :=
    mul_nonneg (density_nonneg q z.1 hq) (density_nonneg 1 z.2 (by norm_num))
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  calc
    _ = (calibrationDensity q z.1 * calibrationDensity 1 z.2) *
        (∫ B : C(ℝ, ℝ), ‖B z.1 * B z.2‖ ∂BM) := by
      simp only [norm_mul, Real.norm_of_nonneg (density_nonneg q z.1 hq),
        Real.norm_of_nonneg (density_nonneg 1 z.2 (by norm_num)), integral_const_mul]
    _ ≤ (calibrationDensity q z.1 * calibrationDensity 1 z.2) *
        ((|z.1| + |z.2|) / 2) :=
      mul_le_mul_of_nonneg_left (abs_product_expectation_le BM hb z.1 z.2).2 hw
    _ = _ := by ring

private theorem weighted_product_expectation
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hb : PathLaws.IsTwoSidedBrownianReal (fun B => B) BM)
    (q : ℝ) (hq : 0 < q) :
    (∀ᵐ B ∂BM, Integrable (fun y => calibrationDensity q y * B y) ∧
      Integrable (fun x => calibrationDensity 1 x * B x)) ∧
    (∀ y : ℝ, Integrable (fun x => calibrationDensity 1 x *
      PathLaws.twoSidedBrownianCovariance x y)) ∧
    Integrable (fun y => calibrationDensity q y *
      (∫ x, calibrationDensity 1 x * PathLaws.twoSidedBrownianCovariance x y)) ∧
    Integrable (fun B : C(ℝ, ℝ) =>
      (∫ y, calibrationDensity q y * B y) * (∫ x, calibrationDensity 1 x * B x)) BM ∧
      (∫ B : C(ℝ, ℝ),
        (∫ y, calibrationDensity q y * B y) * (∫ x, calibrationDensity 1 x * B x) ∂BM) =
      ∫ y, calibrationDensity q y *
        (∫ x, calibrationDensity 1 x * PathLaws.twoSidedBrownianCovariance x y) := by
  let F := fun (B : C(ℝ, ℝ)) (z : ℝ × ℝ) =>
    calibrationDensity q z.1 * calibrationDensity 1 z.2 * (B z.1 * B z.2)
  have hfull : Integrable (Function.uncurry F) (BM.prod (volume.prod volume)) :=
    weighted_product_full BM hb q hq
  have hspace := (weighted_linear_full BM hb q hq).prod_right_ae.and
    (weighted_linear_full BM hb 1 (by norm_num)).prod_right_ae
  -- On the common spatial domain, the product of literal integrals is a double integral.
  have heq : (fun B : C(ℝ, ℝ) =>
      (∫ y, calibrationDensity q y * B y) * (∫ x, calibrationDensity 1 x * B x))
      =ᵐ[BM] (fun B => ∫ z, F B z ∂volume.prod volume) := by
    filter_upwards [hspace] with B hB
    have hprod := hB.1.mul_prod hB.2
    calc
      _ = ∫ y, ∫ x, (calibrationDensity q y * B y) *
          (calibrationDensity 1 x * B x) := by
        simp only [integral_const_mul, integral_mul_const]
      _ = ∫ z : ℝ × ℝ, (calibrationDensity q z.1 * B z.1) *
          (calibrationDensity 1 z.2 * B z.2) ∂volume.prod volume :=
        integral_integral hprod
      _ = _ := by
        apply integral_congr_ae
        filter_upwards [] with z
        dsimp only [F]
        ring
  -- The finite-law provider supplies the contraction before deterministic Fubini.
  have hmean (z : ℝ × ℝ) :
      (∫ B : C(ℝ, ℝ), F B z ∂BM) = calibrationDensity q z.1 *
        calibrationDensity 1 z.2 * PathLaws.twoSidedBrownianCovariance z.1 z.2 := by
    dsimp only [F]
    rw [integral_const_mul, (eval_product BM hb z.1 z.2).2]
  have hcontract : Integrable (fun z : ℝ × ℝ => calibrationDensity q z.1 *
      calibrationDensity 1 z.2 * PathLaws.twoSidedBrownianCovariance z.1 z.2)
      (volume.prod volume) := by
    have hi : Integrable (fun z => ∫ B : C(ℝ, ℝ), F B z ∂BM)
        (volume.prod volume) := hfull.integral_prod_right
    simpa only [hmean] using hi
  have hcollapse (y : ℝ) :
      (∫ x, calibrationDensity q y * calibrationDensity 1 x *
        PathLaws.twoSidedBrownianCovariance y x) = calibrationDensity q y *
          (∫ x, calibrationDensity 1 x * PathLaws.twoSidedBrownianCovariance x y) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with x
    rw [show PathLaws.twoSidedBrownianCovariance y x =
        PathLaws.twoSidedBrownianCovariance x y by
      simp only [PathLaws.twoSidedBrownianCovariance, abs_sub_comm y x, add_comm]]
    ring
  have houter : Integrable (fun y => calibrationDensity q y *
      (∫ x, calibrationDensity 1 x * PathLaws.twoSidedBrownianCovariance x y)) := by
    have hi : Integrable (fun y => ∫ x, calibrationDensity q y * calibrationDensity 1 x *
        PathLaws.twoSidedBrownianCovariance y x) := hcontract.integral_prod_left
    simpa only [hcollapse] using hi
  refine ⟨hspace, fun y => (calibrationDensity_covariance 1 (by norm_num) y).1,
    houter, hfull.integral_prod_left.congr heq.symm, ?_⟩
  rw [integral_congr_ae heq, integral_integral_swap hfull]
  simp only [hmean]
  rw [integral_prod _ hcontract]
  exact integral_congr_ae (ae_of_all _ hcollapse)

local notation "b₁" => (fun B : C(ℝ, ℝ) => ∫ x, calibrationDensity 1 x * B x)
local notation "b₂" => (fun B : C(ℝ, ℝ) => ∫ x, calibrationDensity 1 x * B x ^ 2)
local notation "c₁" => (fun B : C(ℝ, ℝ) => ∫ x, calibrationDensity 2 x * B x)
local notation "c₂" => (fun B : C(ℝ, ℝ) => ∫ x, calibrationDensity 2 x * B x ^ 2)

/-- The four literal spatial coefficients of orders one and two are integrable
on one common conull event; `SHE`, `lm:stat`, lane B repair 2. -/
theorem brownian_calibration_coefficients_integrable
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0) :
    ∀ᵐ B ∂BM,
      Integrable (fun x => calibrationDensity 1 x * B x) ∧
      Integrable (fun x => calibrationDensity 1 x * B x ^ 2) ∧
      Integrable (fun x => calibrationDensity 2 x * B x) ∧
      Integrable (fun x => calibrationDensity 2 x * B x ^ 2) := by
  have hb := (PathLaws.isTwoSidedBrownianReal_iff_drift_one_zero_provider
    BM (fun B => B)).mpr hBM
  filter_upwards [(weighted_linear_full BM hb 1 (by norm_num)).prod_right_ae,
    (weighted_square_full BM hb 1 (by norm_num)).prod_right_ae,
    (weighted_linear_full BM hb 2 (by norm_num)).prod_right_ae,
    (weighted_square_full BM hb 2 (by norm_num)).prod_right_ae] with B hb₁ hb₂ hc₁ hc₂
  exact ⟨hb₁, hb₂, hc₁, hc₂⟩

/-- The four quadratic weighted Brownian moments are respectively one,
one quarter, one half, and one sixth, each with its own integrability claim;
`SHE`, `lm:stat`, lane B repair 2, and route B referee report, §4.
The spatial coefficients have no factorial normalization. -/
theorem brownian_calibration_wick_second_moments
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0) :
    Integrable b₂ BM ∧ (∫ B, b₂ B ∂BM) = 1 ∧
    Integrable (fun B => b₁ B ^ 2) BM ∧ (∫ B, b₁ B ^ 2 ∂BM) = 1 / 4 ∧
    Integrable c₂ BM ∧ (∫ B, c₂ B ∂BM) = 1 / 2 ∧
    Integrable (fun B => c₁ B * b₁ B) BM ∧ (∫ B, c₁ B * b₁ B ∂BM) = 1 / 6 := by
  have hb := (PathLaws.isTwoSidedBrownianReal_iff_drift_one_zero_provider
    BM (fun B => B)).mpr hBM
  -- The diagonal moments use the first absolute moments of the two densities.
  have hb₂ := (weighted_square_expectation BM hb 1 (by norm_num)).2
  have hc₂ := (weighted_square_expectation BM hb 2 (by norm_num)).2
  norm_num at hb₂ hc₂
  -- The double products use the two accepted spatial covariance contractions.
  have hb₁ := (weighted_product_expectation BM hb 1 (by norm_num)).2.2.2
  rw [calibration_wick_covariance.2.2] at hb₁
  have hc₁ := (weighted_product_expectation BM hb 2 (by norm_num)).2.2.2
  rw [calibration_wick_mixed_covariance.2.2] at hc₁
  have hsq : Integrable (fun B => b₁ B ^ 2) BM ∧
      (∫ B, b₁ B ^ 2 ∂BM) = 1 / 4 := by
    simpa only [pow_two] using hb₁
  exact ⟨hb₂.1, hb₂.2, hsq.1, hsq.2, hc₂.1, hc₂.2, hc₁.1, hc₁.2⟩

/-- The expected literal quadratic reciprocal coefficient is minus one quarter;
`SHE`, `lm:stat`, lane B repair 2, and route B referee report, §4. -/
theorem brownian_calibration_reciprocal_second_coefficient
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0) :
    Integrable (fun B => b₁ B ^ 2 - b₂ B / 2) BM ∧
      (∫ B, b₁ B ^ 2 - b₂ B / 2 ∂BM) = -1 / 4 := by
  obtain ⟨hi₂, he₂, hisq, hesq, _, _, _, _⟩ :=
    brownian_calibration_wick_second_moments BM hBM
  -- Linearity applies to the displayed polynomial with both terms integrable.
  exact ⟨hisq.sub (hi₂.div_const 2), by
    rw [integral_sub hisq (hi₂.div_const 2), integral_div, hesq, he₂]
    norm_num⟩

/-- The expected literal quadratic coefficient of the numerator times the
squared reciprocal is one twelfth; `SHE`, `lm:stat`, lane B repair 2, and
route B referee report, §4. The factors two and four retain the literal
rate-two numerator derivatives. -/
theorem brownian_calibration_ratio_second_coefficient
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0) :
    Integrable (fun B => 2 * c₂ B - 4 * (c₁ B * b₁ B) + 3 * b₁ B ^ 2 - b₂ B) BM ∧
      (∫ B, 2 * c₂ B - 4 * (c₁ B * b₁ B) + 3 * b₁ B ^ 2 - b₂ B ∂BM) = 1 / 12 := by
  obtain ⟨hib, heb, hisq, hesq, hic, hec, him, hem⟩ :=
    brownian_calibration_wick_second_moments BM hBM
  have hid : Integrable (fun B => 2 * c₂ B - 4 * (c₁ B * b₁ B)) BM :=
    (hic.const_mul 2).sub (him.const_mul 4)
  have hia : Integrable (fun B => 2 * c₂ B - 4 * (c₁ B * b₁ B) + 3 * b₁ B ^ 2) BM :=
    hid.add (hisq.const_mul 3)
  -- Integrate the actual coefficient polynomial, then insert the four moments.
  refine ⟨hia.sub hib, ?_⟩
  rw [integral_sub hia hib, integral_add hid (hisq.const_mul 3),
    integral_sub (hic.const_mul 2) (him.const_mul 4), integral_const_mul,
    integral_const_mul, integral_const_mul, hec, hem, hesq, heb]
  norm_num

/-- Negating the centered rate-one Brownian path preserves its exact original
path law; `SHE`, `lm:stat`, lane B repair 2, odd Wick coefficients in §4 of
the route B referee report. -/
theorem brownian_calibration_neg_identDistrib
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0) :
    IdentDistrib (fun B : C(ℝ, ℝ) => -B) (fun B => B) BM BM := by
  have hb := (PathLaws.isTwoSidedBrownianReal_iff_drift_one_zero_provider
    BM (fun B => B)).mpr hBM
  exact hb.neg_paths.identDistrib_provider hb

end KPZErgodicity.StationaryMean

end
