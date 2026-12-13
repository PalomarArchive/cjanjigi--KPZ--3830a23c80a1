module

public import KPZErgodicity.Main.Green.StationaryMeanCalibrationCovariance
public import PathLaws.Brownian.DriftedLawsAux
public import PathLaws.StochasticIntegral.QuadraticSumsAux

@[expose] public section

/-! # Fourth Brownian moments in stationary calibration

Source: `SHE`, `lm:stat`, lane B repair 2, and the route B referee report, §4.
The spatial moments here have no factorial normalization.
-/

open MeasureTheory ProbabilityTheory

namespace KPZErgodicity.StationaryMean

/-- Four observations of the original centered rate-one Brownian path have
the three covariance pairings, including repeated times; `SHE`, `lm:stat`,
lane B repair 2. -/
theorem brownian_integral_mul_four_eval
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (a b c d : ℝ) :
    Integrable (fun B => B a * B b * B c * B d) BM ∧
      (∫ B, B a * B b * B c * B d ∂BM) =
        PathLaws.twoSidedBrownianCovariance a b *
          PathLaws.twoSidedBrownianCovariance c d +
        PathLaws.twoSidedBrownianCovariance a c *
          PathLaws.twoSidedBrownianCovariance b d +
        PathLaws.twoSidedBrownianCovariance a d *
          PathLaws.twoSidedBrownianCovariance b c := by
  have hb := (PathLaws.isTwoSidedBrownianReal_iff_drift_one_zero_provider
    BM (fun B => B)).mpr hBM
  let t : Fin 4 → ℝ := ![a, b, c, d]
  obtain ⟨hg, hm, hc⟩ := hb.finite_dimensional_laws_provider t
  -- Work on the actual finite-dimensional image, which can be singular.
  let X (B : C(ℝ, ℝ)) : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 (fun i => B (t i))
  have hX : HasGaussianLaw X BM := hg.toLp_pi 2
  let μ := BM.map X
  have : IsGaussian μ := hX.isGaussian_map
  have hmean (i : Fin 4) : (∫ v : EuclideanSpace ℝ (Fin 4), v i ∂μ) = 0 := by
    rw [show (∫ v : EuclideanSpace ℝ (Fin 4), v i ∂μ) =
      ∫ B, B (t i) ∂BM from integral_map hX.aemeasurable (by fun_prop)]
    exact (hm i).2
  have hcenter : (∫ v : EuclideanSpace ℝ (Fin 4), v ∂μ) = 0 := by
    ext i
    have hi := (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm
      (μ := μ) IsGaussian.integrable_id
    change (∫ v : EuclideanSpace ℝ (Fin 4), v ∂μ) i = 0
    exact hi.symm.trans (hmean i)
  -- Pull the first and second coordinate expectations across that image map.
  have hcov (i j : Fin 4) : covarianceBilinDual μ
      (EuclideanSpace.proj i) (EuclideanSpace.proj j) =
        PathLaws.twoSidedBrownianCovariance (t i) (t j) := by
    rw [covarianceBilinDual_apply' IsGaussian.memLp_two_id]
    simp only [id_eq, hcenter, sub_zero, EuclideanSpace.coe_proj]
    rw [show (∫ v : EuclideanSpace ℝ (Fin 4), v i * v j ∂μ) =
      ∫ B, B (t i) * B (t j) ∂BM from integral_map hX.aemeasurable (by fun_prop)]
    exact (hc i j).2
  have hw := PathLaws.integral_mul_four_dual_gaussian hcenter
    (EuclideanSpace.proj 0) (EuclideanSpace.proj 1)
    (EuclideanSpace.proj 2) (EuclideanSpace.proj 3)
  simp only [hcov, EuclideanSpace.coe_proj] at hw
  refine ⟨hw.1.comp_aemeasurable hX.aemeasurable, ?_⟩
  exact (integral_map hX.aemeasurable (by fun_prop)).symm.trans hw.2

/-- The single-site fourth moment is three times the squared absolute time;
`SHE`, `lm:stat`, lane B repair 2. -/
theorem brownian_integral_fourth_eval
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (x : ℝ) :
    Integrable (fun B => B x ^ 4) BM ∧
      (∫ B, B x ^ 4 ∂BM) = 3 * |x| ^ 2 := by
  have h := brownian_integral_mul_four_eval BM hBM x x x x
  have hp : (fun B : C(ℝ, ℝ) => B x * B x * B x * B x) =
      (fun B => B x ^ 4) := funext fun B => by ring
  have hk : PathLaws.twoSidedBrownianCovariance x x = |x| := by
    simp only [PathLaws.twoSidedBrownianCovariance, sub_self, abs_zero]
    ring
  rw [hp, hk] at h
  exact ⟨h.1, h.2.trans (by ring)⟩

private theorem abs_mul_four_le (a b c d : ℝ) :
    |a * b * c * d| ≤ (a ^ 4 + b ^ 4 + c ^ 4 + d ^ 4) / 4 := by
  rw [abs_mul, abs_mul, abs_mul]
  have h₁ := sq_nonneg (|a| * |b| - |c| * |d|)
  have h₂ := sq_nonneg (a ^ 2 - b ^ 2)
  have h₃ := sq_nonneg (c ^ 2 - d ^ 2)
  nlinarith only [h₁, h₂, h₃, sq_abs a, sq_abs b, sq_abs c, sq_abs d]

/-- Weighted spatial Fubini for four Brownian observations, justified by one
integrable sum of squared times; `SHE`, `lm:stat`, lane B repair 2. -/
theorem brownian_weighted_four_fubini
    {S : Type*} [MeasurableSpace S] (ρ : Measure S) [SFinite ρ]
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (t : Fin 4 → S → ℝ) (ht : ∀ i, Measurable (t i))
    (w : S → ℝ) (hw : Measurable w) (hw₀ : ∀ s, 0 ≤ w s)
    (hdom : Integrable (fun s => w s *
      (|t 0 s| ^ 2 + |t 1 s| ^ 2 + |t 2 s| ^ 2 + |t 3 s| ^ 2)) ρ) :
    Integrable (fun p : S × C(ℝ, ℝ) => w p.1 *
      (p.2 (t 0 p.1) * p.2 (t 1 p.1) * p.2 (t 2 p.1) * p.2 (t 3 p.1)))
      (ρ.prod BM) ∧
    Integrable (fun B => ∫ s, w s *
      (B (t 0 s) * B (t 1 s) * B (t 2 s) * B (t 3 s)) ∂ρ) BM ∧
    Integrable (fun s => w s *
      (PathLaws.twoSidedBrownianCovariance (t 0 s) (t 1 s) *
          PathLaws.twoSidedBrownianCovariance (t 2 s) (t 3 s) +
        PathLaws.twoSidedBrownianCovariance (t 0 s) (t 2 s) *
          PathLaws.twoSidedBrownianCovariance (t 1 s) (t 3 s) +
        PathLaws.twoSidedBrownianCovariance (t 0 s) (t 3 s) *
          PathLaws.twoSidedBrownianCovariance (t 1 s) (t 2 s))) ρ ∧
    (∫ B, (∫ s, w s *
      (B (t 0 s) * B (t 1 s) * B (t 2 s) * B (t 3 s)) ∂ρ) ∂BM) =
      ∫ s, w s *
        (PathLaws.twoSidedBrownianCovariance (t 0 s) (t 1 s) *
            PathLaws.twoSidedBrownianCovariance (t 2 s) (t 3 s) +
          PathLaws.twoSidedBrownianCovariance (t 0 s) (t 2 s) *
            PathLaws.twoSidedBrownianCovariance (t 1 s) (t 3 s) +
          PathLaws.twoSidedBrownianCovariance (t 0 s) (t 3 s) *
            PathLaws.twoSidedBrownianCovariance (t 1 s) (t 2 s)) ∂ρ := by
  have hm (i : Fin 4) : Measurable (fun p : S × C(ℝ, ℝ) => p.2 (t i p.1)) :=
    continuous_eval.measurable.comp (measurable_snd.prodMk ((ht i).comp measurable_fst))
  have hmeas := (hw.comp measurable_fst).mul
    ((((hm 0).mul (hm 1)).mul (hm 2)).mul (hm 3))
  have hsec (s : S) :=
    (brownian_integral_mul_four_eval BM hBM (t 0 s) (t 1 s) (t 2 s) (t 3 s)).1.const_mul (w s)
  -- The four-factor arithmetic-geometric mean bound precedes every exchange.
  have hbound (s : S) : (∫ B, ‖w s *
      (B (t 0 s) * B (t 1 s) * B (t 2 s) * B (t 3 s))‖ ∂BM) ≤
      (3 / 4) * (w s *
        (|t 0 s| ^ 2 + |t 1 s| ^ 2 + |t 2 s| ^ 2 + |t 3 s| ^ 2)) := by
    have hi (i : Fin 4) := (brownian_integral_fourth_eval BM hBM (t i s)).1
    have hiSum := (((hi 0).fun_add (hi 1)).fun_add (hi 2)).fun_add (hi 3)
    have hle := integral_mono (hsec s).norm ((hiSum.const_mul (w s)).div_const 4)
      (fun B => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw₀ s), mul_div_assoc]
        exact mul_le_mul_of_nonneg_left (abs_mul_four_le _ _ _ _) (hw₀ s))
    rw [integral_div, integral_const_mul,
      integral_add (((hi 0).fun_add (hi 1)).fun_add (hi 2)) (hi 3),
      integral_add ((hi 0).fun_add (hi 1)) (hi 2), integral_add (hi 0) (hi 1)] at hle
    simp only [(brownian_integral_fourth_eval BM hBM _).2] at hle
    convert hle using 1
    ring
  have hprod : Integrable (fun p : S × C(ℝ, ℝ) => w p.1 *
      (p.2 (t 0 p.1) * p.2 (t 1 p.1) * p.2 (t 2 p.1) * p.2 (t 3 p.1)))
      (ρ.prod BM) := by
    apply (integrable_prod_iff hmeas.aestronglyMeasurable).mpr
    refine ⟨ae_of_all _ hsec, (hdom.const_mul (3 / 4)).mono'
      hmeas.stronglyMeasurable.norm.integral_prod_right'.aestronglyMeasurable ?_⟩
    filter_upwards [] with s
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    exact hbound s
  have hdet := hprod.integral_prod_left
  simp_rw [integral_const_mul,
    (brownian_integral_mul_four_eval BM hBM _ _ _ _).2] at hdet
  refine ⟨hprod, hprod.integral_prod_right, hdet, ?_⟩
  rw [← integral_integral_swap hprod]
  apply integral_congr_ae
  filter_upwards [] with s
  rw [integral_const_mul,
    (brownian_integral_mul_four_eval BM hBM (t 0 s) (t 1 s) (t 2 s) (t 3 s)).2]

/-- The unscaled fourth spatial moment has expectation six, with both
spatial and Brownian integrability; `SHE`, `lm:stat`, lane B repair 2. -/
theorem brownian_calibration_b4
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0) :
    (∀ᵐ B ∂BM, Integrable (fun x => calibrationDensity 1 x * B x ^ 4)) ∧
    Integrable (fun B => ∫ x, calibrationDensity 1 x * B x ^ 4) BM ∧
      (∫ B, (∫ x, calibrationDensity 1 x * B x ^ 4) ∂BM) = 6 := by
  have hdom : Integrable (fun x => calibrationDensity 1 x *
      (|x| ^ 2 + |x| ^ 2 + |x| ^ 2 + |x| ^ 2)) := by
    convert (calibrationDensity_sq_moment 1 (by norm_num)).1.const_mul 4 using 1
    ext x
    ring
  obtain ⟨hi, hm, _, he⟩ := brownian_weighted_four_fubini volume BM hBM (fun _ x => x)
    (fun _ => measurable_id) (calibrationDensity 1)
    (by unfold calibrationDensity; fun_prop) (fun x => by unfold calibrationDensity; positivity) hdom
  have hp (B : C(ℝ, ℝ)) (x : ℝ) : calibrationDensity 1 x *
      (B x * B x * B x * B x) = calibrationDensity 1 x * B x ^ 4 := by ring
  have hspace := hi.prod_left_ae
  change ∀ᵐ B ∂BM, Integrable (fun x => calibrationDensity 1 x *
    (B x * B x * B x * B x)) at hspace
  simp_rw [hp] at hspace hm he
  refine ⟨hspace, hm, ?_⟩
  have hk (x : ℝ) : PathLaws.twoSidedBrownianCovariance x x = |x| := by
    simp only [PathLaws.twoSidedBrownianCovariance, sub_self, abs_zero]
    ring
  simp only [hk] at he
  rw [he]
  calc
    _ = 3 * ∫ x, calibrationDensity 1 x * |x| ^ 2 := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [] with x
      ring
    _ = 6 := by rw [(calibrationDensity_sq_moment 1 (by norm_num)).2]; norm_num

local notation "w" => calibrationDensity 1
local notation "k" => PathLaws.twoSidedBrownianCovariance

private theorem density_nonneg (x : ℝ) : 0 ≤ w x := by
  unfold calibrationDensity
  positivity

private theorem covariance_diag (x : ℝ) : k x x = |x| := by
  simp only [PathLaws.twoSidedBrownianCovariance, sub_self, abs_zero]
  ring

private theorem covariance_bounds (x y : ℝ) : 0 ≤ k x y ∧ k x y ≤ |x| := by
  have h₁ := abs_sub x y
  have h₂ := abs_sub_abs_le_abs_sub y x
  rw [abs_sub_comm y x] at h₂
  unfold PathLaws.twoSidedBrownianCovariance
  constructor <;> linarith only [h₁, h₂]

/-- All four unscaled spatial moments are defined on one conull event;
`SHE`, `lm:stat`, lane B repair 2. -/
theorem brownian_calibration_spatial_moments
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0) :
    ∀ᵐ B ∂BM, ∀ j : ℕ, j ≤ 4 → Integrable (fun x => w x * B x ^ j) := by
  filter_upwards [(brownian_calibration_b4 BM hBM).1] with B hB
  intro j hj
  apply ((calibrationDensity_mass 1 (by norm_num)).1.add hB).mono'
    (by unfold calibrationDensity; exact (by fun_prop : Continuous
      (fun x => 1 * Real.exp (-1 * |x|) / 2 * B x ^ j)).aestronglyMeasurable)
  filter_upwards [] with x
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (density_nonneg x), abs_pow]
  have hpow : |B x| ^ j ≤ 1 + B x ^ 4 := by
    by_cases h : |B x| ≤ 1
    · exact (pow_le_one₀ (abs_nonneg _) h).trans
        (le_add_of_nonneg_right (by positivity))
    · have heven : |B x| ^ 4 = B x ^ 4 := by
        simp only [show 4 = 2 * 2 from rfl, pow_mul, sq_abs]
      exact (pow_le_pow_right₀ (by linarith : 1 ≤ |B x|) hj).trans
        (by rw [heven]; exact le_add_of_nonneg_left zero_le_one)
  simpa only [Pi.add_apply, mul_add, mul_one] using
    mul_le_mul_of_nonneg_left hpow (density_nonneg x)

private theorem two_time_dom (t : Fin 4 → Bool) :
    Integrable (fun p : ℝ × ℝ => w p.1 * w p.2 *
      (|(if t 0 then p.1 else p.2)| ^ 2 + |(if t 1 then p.1 else p.2)| ^ 2 +
       |(if t 2 then p.1 else p.2)| ^ 2 + |(if t 3 then p.1 else p.2)| ^ 2))
      (volume.prod volume) := by
  have hi (i : Fin 4) : Integrable (fun p : ℝ × ℝ => w p.1 * w p.2 *
      |(if t i then p.1 else p.2)| ^ 2) (volume.prod volume) := by
    cases h : t i
    · simpa only [h, Bool.false_eq_true, ↓reduceIte, mul_assoc] using
        (calibrationDensity_mass 1 (by norm_num)).1.mul_prod
          (calibrationDensity_sq_moment 1 (by norm_num)).1
    · convert (calibrationDensity_sq_moment 1 (by norm_num)).1.mul_prod
        (calibrationDensity_mass 1 (by norm_num)).1 using 1
      ext p
      simp only [↓reduceIte]
      ring
  convert (((hi 0).add (hi 1)).add (hi 2)).add (hi 3) using 1
  ext p
  simp only [Pi.add_apply]
  ring

/-- The unscaled contraction of the first and third spatial moments is
nine eighths; `SHE`, `lm:stat`, lane B repair 2. -/
theorem brownian_calibration_b1_b3
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0) :
    Integrable (fun B => (∫ x, w x * B x) * (∫ y, w y * B y ^ 3)) BM ∧
      (∫ B, (∫ x, w x * B x) * (∫ y, w y * B y ^ 3) ∂BM) = 9 / 8 := by
  obtain ⟨_, hi, _, he⟩ := brownian_weighted_four_fubini (volume.prod volume) BM hBM
    ![Prod.fst, Prod.snd, Prod.snd, Prod.snd]
    (by
      intro i
      fin_cases i <;>
        simp only [Matrix.cons_val_zero', Matrix.cons_val_succ'] <;> fun_prop)
    (fun p => w p.1 * w p.2) (by unfold calibrationDensity; fun_prop)
    (fun p => mul_nonneg (density_nonneg _) (density_nonneg _))
    (two_time_dom ![true, false, false, false])
  have hread (B : C(ℝ, ℝ)) : (∫ p : ℝ × ℝ, w p.1 * w p.2 *
      (B p.1 * B p.2 * B p.2 * B p.2) ∂volume.prod volume) =
      (∫ x, w x * B x) * (∫ y, w y * B y ^ 3) := by
    convert integral_prod_mul (μ := (volume : Measure ℝ)) (ν := volume)
      (fun x => w x * B x) (fun y => w y * B y ^ 3) using 1
    congr 1
    ext p
    ring
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at hi he
  simp_rw [hread] at hi he
  refine ⟨hi, he.trans ?_⟩
  -- The three pairings coincide when the last three times agree.
  have hdet : Integrable (fun p : ℝ × ℝ => w p.1 * w p.2 * k p.1 p.2 * |p.2|)
      (volume.prod volume) := by
    apply ((calibrationDensity_abs_moment 1 (by norm_num)).1.mul_prod
      (calibrationDensity_abs_moment 1 (by norm_num)).1).mono'
      (by unfold calibrationDensity PathLaws.twoSidedBrownianCovariance; fun_prop)
    filter_upwards [] with p
    have hk := (covariance_bounds p.1 p.2).1
    have hwx := density_nonneg p.1
    have hwy := density_nonneg p.2
    rw [Real.norm_of_nonneg (by positivity)]
    calc
      _ ≤ w p.1 * w p.2 * |p.1| * |p.2| := by
        gcongr; exact (covariance_bounds _ _).2
      _ = _ := by ring
  calc
    _ = 3 * ∫ p : ℝ × ℝ, w p.1 * w p.2 * k p.1 p.2 * |p.2|
        ∂volume.prod volume := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [] with p
      simp only [covariance_diag]
      ring
    _ = 3 * ∫ y, w y * |y| * (∫ x, w x * k x y) := by
      rw [integral_prod_symm _ hdet]
      congr 1
      apply integral_congr_ae
      filter_upwards [] with y
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [] with x
      ring
    _ = 9 / 8 := by rw [calibration_wick_abs_covariance.2.2]; norm_num

/-- The unscaled squared second spatial moment has expectation three halves;
`SHE`, `lm:stat`, lane B repair 2. -/
theorem brownian_calibration_b2_sq
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0) :
    Integrable (fun B => (∫ x, w x * B x ^ 2) ^ 2) BM ∧
      (∫ B, (∫ x, w x * B x ^ 2) ^ 2 ∂BM) = 3 / 2 := by
  obtain ⟨_, hi, _, he⟩ := brownian_weighted_four_fubini (volume.prod volume) BM hBM
    ![Prod.fst, Prod.fst, Prod.snd, Prod.snd]
    (by
      intro i
      fin_cases i <;>
        simp only [Matrix.cons_val_zero', Matrix.cons_val_succ'] <;> fun_prop)
    (fun p => w p.1 * w p.2) (by unfold calibrationDensity; fun_prop)
    (fun p => mul_nonneg (density_nonneg _) (density_nonneg _))
    (two_time_dom ![true, true, false, false])
  have hread (B : C(ℝ, ℝ)) : (∫ p : ℝ × ℝ, w p.1 * w p.2 *
      (B p.1 * B p.1 * B p.2 * B p.2) ∂volume.prod volume) =
      (∫ x, w x * B x ^ 2) ^ 2 := by
    rw [pow_two, ← integral_prod_mul (μ := (volume : Measure ℝ)) (ν := volume)]
    apply integral_congr_ae
    filter_upwards [] with p
    ring
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at hi he
  simp_rw [hread] at hi he
  refine ⟨hi, he.trans ?_⟩
  -- Separate the absolute-time pairing from the two squared-covariance pairings.
  have habs := (calibrationDensity_abs_moment 1 (by norm_num)).1.mul_prod
    (calibrationDensity_abs_moment 1 (by norm_num)).1
  have hsq : Integrable (fun p : ℝ × ℝ => w p.1 * w p.2 * k p.1 p.2 ^ 2)
      (volume.prod volume) := by
    apply ((calibrationDensity_sq_moment 1 (by norm_num)).1.mul_prod
      (calibrationDensity_mass 1 (by norm_num)).1).mono'
      (by unfold calibrationDensity PathLaws.twoSidedBrownianCovariance; fun_prop)
    filter_upwards [] with p
    have hx := density_nonneg p.1
    have hy := density_nonneg p.2
    rw [Real.norm_of_nonneg (by positivity)]
    calc
      _ ≤ w p.1 * w p.2 * |p.1| ^ 2 := by
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (covariance_bounds _ _).1 (covariance_bounds _ _).2 2)
          (mul_nonneg hx hy)
      _ = _ := by ring
  calc
    _ = (∫ p : ℝ × ℝ, (w p.1 * |p.1|) * (w p.2 * |p.2|)
        ∂volume.prod volume) +
        2 * ∫ p : ℝ × ℝ, w p.1 * w p.2 * k p.1 p.2 ^ 2 ∂volume.prod volume := by
      rw [← integral_const_mul, ← integral_add habs (hsq.const_mul 2)]
      apply integral_congr_ae
      filter_upwards [] with p
      simp only [covariance_diag]
      ring
    _ = 3 / 2 := by
      rw [integral_prod_mul (fun x : ℝ => w x * |x|) (fun y : ℝ => w y * |y|),
        (calibrationDensity_abs_moment 1 (by norm_num)).2,
        integral_prod_symm _ hsq]
      have heq : (∫ y, ∫ x, w x * w y * k x y ^ 2) =
          ∫ y, w y * (∫ x, w x * k x y ^ 2) := by
        apply integral_congr_ae
        filter_upwards [] with y
        rw [← integral_const_mul]
        apply integral_congr_ae
        filter_upwards [] with x
        ring
      rw [heq, calibration_wick_squared_covariance.2.2]
      norm_num

private theorem pairing_integrable
    {S : Type*} [MeasurableSpace S] {ρ : Measure S} (v a b c d : S → ℝ)
    (hv : ∀ s, 0 ≤ v s)
    (hm : AEStronglyMeasurable (fun s => v s * (k (a s) (b s) * k (c s) (d s))) ρ)
    (hi : Integrable (fun s => v s * (|a s| ^ 2 + |c s| ^ 2)) ρ) :
    Integrable (fun s => v s * (k (a s) (b s) * k (c s) (d s))) ρ := by
  apply hi.mono' hm
  filter_upwards [] with s
  obtain ⟨h₁, h₂⟩ := covariance_bounds (a s) (b s)
  obtain ⟨h₃, h₄⟩ := covariance_bounds (c s) (d s)
  rw [Real.norm_of_nonneg (mul_nonneg (hv s) (mul_nonneg h₁ h₃))]
  apply mul_le_mul_of_nonneg_left _ (hv s)
  have hp := mul_le_mul h₂ h₄ h₃ (abs_nonneg (a s))
  nlinarith only [hp, sq_nonneg (|a s| - |c s|), sq_nonneg |a s|, sq_nonneg |c s|]

/-- The unscaled contraction of two first spatial moments with the second
is five twelfths; `SHE`, `lm:stat`, lane B repair 2. -/
theorem brownian_calibration_b1_sq_b2
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0) :
    Integrable (fun B => (∫ x, w x * B x) ^ 2 * (∫ z, w z * B z ^ 2)) BM ∧
      (∫ B, (∫ x, w x * B x) ^ 2 * (∫ z, w z * B z ^ 2) ∂BM) = 5 / 12 := by
  let ρ : Measure ((ℝ × ℝ) × ℝ) := (volume.prod volume).prod volume
  let v (p : (ℝ × ℝ) × ℝ) := w p.1.1 * w p.1.2 * w p.2
  have hv (p) : 0 ≤ v p := mul_nonneg
    (mul_nonneg (density_nonneg _) (density_nonneg _)) (density_nonneg _)
  have hm := (calibrationDensity_mass 1 (by norm_num)).1
  have hs := (calibrationDensity_sq_moment 1 (by norm_num)).1
  have hx : Integrable (fun p => v p * |p.1.1| ^ 2) ρ := by
    convert (hs.mul_prod hm).mul_prod hm using 1
    ext p
    dsimp only [v]
    ring
  have hy : Integrable (fun p => v p * |p.1.2| ^ 2) ρ := by
    convert (hm.mul_prod hs).mul_prod hm using 1
    ext p
    dsimp only [v]
    ring
  have hz : Integrable (fun p => v p * |p.2| ^ 2) ρ := by
    convert (hm.mul_prod hm).mul_prod hs using 1
    ext p
    dsimp only [v]
    ring
  have hdom : Integrable (fun p => v p *
      (|p.1.1| ^ 2 + |p.1.2| ^ 2 + |p.2| ^ 2 + |p.2| ^ 2)) ρ := by
    convert ((hx.fun_add hy).fun_add hz).fun_add hz using 1
    ext p
    ring
  obtain ⟨_, hi, _, he⟩ := brownian_weighted_four_fubini ρ BM hBM
    ![(fun p => p.1.1), (fun p => p.1.2), Prod.snd, Prod.snd]
    (by intro i; fin_cases i <;>
      simp only [Matrix.cons_val_zero', Matrix.cons_val_succ'] <;> fun_prop)
    v (by dsimp only [v]; unfold calibrationDensity; fun_prop) hv hdom
  have hread (B : C(ℝ, ℝ)) : (∫ p, v p *
      (B p.1.1 * B p.1.2 * B p.2 * B p.2) ∂ρ) =
      (∫ x, w x * B x) ^ 2 * (∫ z, w z * B z ^ 2) := by
    have hxy := integral_prod_mul (μ := (volume : Measure ℝ)) (ν := volume)
      (fun x => w x * B x) (fun y => w y * B y)
    rw [pow_two, ← hxy, ← integral_prod_mul (μ := volume.prod volume) (ν := volume)]
    apply integral_congr_ae
    filter_upwards [] with p
    dsimp only [v]
    ring
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at hi he
  simp_rw [hread] at hi he
  refine ⟨hi, he.trans ?_⟩
  -- Factor the first pairing into its time moment and covariance integral.
  have h₁ : Integrable (fun p => v p * (k p.1.1 p.1.2 * k p.2 p.2)) ρ :=
    pairing_integrable v _ _ _ _ hv
      (by dsimp only [v]; unfold calibrationDensity PathLaws.twoSidedBrownianCovariance; fun_prop)
      (by convert hx.fun_add hz using 1; ext p; ring)
  have h₂ : Integrable (fun p => v p * (k p.1.1 p.2 * k p.1.2 p.2)) ρ :=
    pairing_integrable v _ _ _ _ hv
      (by dsimp only [v]; unfold calibrationDensity PathLaws.twoSidedBrownianCovariance; fun_prop)
      (by convert hx.fun_add hy using 1; ext p; ring)
  calc
    _ = (∫ p, v p * (k p.1.1 p.1.2 * k p.2 p.2) ∂ρ) +
        2 * ∫ p, v p * (k p.1.1 p.2 * k p.1.2 p.2) ∂ρ := by
      rw [← integral_const_mul, ← integral_add h₁ (h₂.const_mul 2)]
      apply integral_congr_ae
      filter_upwards [] with p
      ring
    _ = (1 / 4) * 1 + 2 * (1 / 12) := by
      have he₁ : (∫ p, v p * (k p.1.1 p.1.2 * k p.2 p.2) ∂ρ) = 1 / 4 * 1 := by
        calc
          _ = (∫ p : ℝ × ℝ, w p.1 * w p.2 * k p.1 p.2 ∂volume.prod volume) *
              (∫ z, w z * |z|) := by
            rw [← integral_prod_mul]
            apply integral_congr_ae
            filter_upwards [] with p
            dsimp only [v]
            rw [covariance_diag]
            ring
          _ = _ := by
            have hiCov : Integrable (fun p : ℝ × ℝ => w p.1 * w p.2 * k p.1 p.2)
                (volume.prod volume) :=
              pairing_integrable (fun p => w p.1 * w p.2) Prod.fst Prod.snd
                (fun _ => 1) (fun _ => 1)
                (fun p => mul_nonneg (density_nonneg _) (density_nonneg _))
                (by unfold calibrationDensity PathLaws.twoSidedBrownianCovariance; fun_prop)
                (by
                  convert ((hs.fun_add hm).mul_prod hm) using 1
                  ext p
                  ring) |>.congr (ae_of_all _ (fun p => by simp [covariance_diag]))
            rw [integral_prod_symm _ hiCov,
              (calibrationDensity_abs_moment 1 (by norm_num)).2]
            have hinner (y : ℝ) : (∫ x, w x * w y * k x y) =
                w y * (∫ x, w x * k x y) := by
              rw [← integral_const_mul]
              apply integral_congr_ae
              filter_upwards [] with x
              ring
            simp_rw [hinner]
            rw [calibration_wick_covariance.2.2]
            norm_num
      have he₂ : (∫ p, v p * (k p.1.1 p.2 * k p.1.2 p.2) ∂ρ) = 1 / 12 := by
        rw [integral_prod_symm _ h₂]
        calc
          _ = ∫ z, w z * (∫ x, w x * k x z) ^ 2 := by
            apply integral_congr_ae
            filter_upwards [] with z
            rw [pow_two, ← integral_prod_mul (μ := (volume : Measure ℝ)) (ν := volume),
              ← integral_const_mul]
            apply integral_congr_ae
            filter_upwards [] with p
            dsimp only [v]
            ring
          _ = 1 / 12 := calibration_wick_mean_covariance_sq.2.2
      rw [he₁, he₂]
    _ = 5 / 12 := by norm_num

end KPZErgodicity.StationaryMean
