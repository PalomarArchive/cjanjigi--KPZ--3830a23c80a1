module
public import KPZInvariance.Chaos.KernelGapIntegrals
public import GreensCDRP.WalshChaos.RhoKNorm
public import GaussianAnalysis.Probability.GaussianAbsoluteMoments
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology Convolution
namespace KPZInvariance
/-- The unnormalized squared chronological kernel norm, including order zero; [BI-6.1]. -/
theorem lintegral_rhoK_sq (n : ℕ) (s y t x : ℝ) (hst : s < t) : (∫⁻ p : Fin n → ℝ × ℝ, ENNReal.ofReal (GreensCDRP.rhoK n s y t x p ^ 2)) =
    ENNReal.ofReal (GreensCDRP.heat (t - s) (x - y) ^ 2 * (Real.sqrt Real.pi / ((2 : ℝ) ^ n * Real.Gamma (((n : ℝ) + 1) / 2)) * (t - s) ^
    ((n : ℝ) / 2))) := by
  have hh : GreensCDRP.heat (t - s) (x - y) ≠ 0 :=
    (GreensCDRP.HeatKernel.heat_pos (sub_pos.mpr hst) _).ne'
  have hpoint (p : Fin n → ℝ × ℝ) :
      ENNReal.ofReal (GreensCDRP.rhoK n s y t x p ^ 2) =
        ENNReal.ofReal (GreensCDRP.heat (t - s) (x - y) ^ 2) *
          ENNReal.ofReal ((GreensCDRP.rhoK n s y t x p /
            GreensCDRP.heat (t - s) (x - y)) ^ 2) := by
    rw [← ENNReal.ofReal_mul (sq_nonneg _)]
    congr 1
    field_simp
  simp_rw [hpoint]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    (GreensCDRP.memLp_and_lintegral_normalized_rhoK_sq n s y t x hst).2,
    ← ENNReal.ofReal_mul (sq_nonneg _)]
/-- Exponential growth makes the endpoint integral integrable; [BI-6.1]. -/
theorem rhoK_integrable_of_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (b : ℝ → E) (hb :
    StronglyMeasurable b) (c : ℝ) (hbound : ∀ y, ‖b y‖ ≤ Real.exp (c * y) + Real.exp (-c * y)) (n : ℕ) (s t x : ℝ) (p : Fin n → ℝ
    × ℝ) : Integrable (fun y => GreensCDRP.rhoK n s y t x p • b y) := by
  have hm := (rhoK_exp_integrable n s t x c p).add (rhoK_exp_integrable n s t x (-c) p)
  apply hm.mono' ((measurable_rhoK_comp n measurable_const measurable_id measurable_const
    measurable_const measurable_const).stronglyMeasurable.smul hb).aestronglyMeasurable
  filter_upwards [] with y
  change ‖GreensCDRP.rhoK n s y t x p • b y‖ ≤ _ + _
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (GreensCDRP.rhoK_nonneg _ _ _ _ _ _)]
  simpa only [mul_add] using mul_le_mul_of_nonneg_left (hbound y) (GreensCDRP.rhoK_nonneg _ _ _ _ _ _)
private theorem exp_abs_le (c y : ℝ) : Real.exp (c * |y|) ≤ Real.exp (c * y) + Real.exp (-c * y) := by
  by_cases hy : 0 ≤ y
  · rw [abs_of_nonneg hy]; exact le_add_of_nonneg_right (Real.exp_nonneg _)
  · rw [abs_of_neg (lt_of_not_ge hy), mul_neg, neg_mul]; exact le_add_of_nonneg_left (Real.exp_nonneg _)
/-- Exponential spatial growth gives a guarded Banach-valued endpoint integral; [BI-6.1]. -/
theorem rhoK_integrable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (b : ℝ → E) (hb :
    StronglyMeasurable b) (hbound : ∀ y, ‖b y‖ ≤ Real.exp |y|) (n : ℕ) (s t x : ℝ) (p : Fin n → ℝ × ℝ) : Integrable (fun y =>
    GreensCDRP.rhoK n s y t x p • b y) :=
  rhoK_integrable_of_bound b hb 1 (fun y => (hbound y).trans
    (by simpa only [one_mul, neg_one_mul] using exp_abs_le 1 y)) n s t x p
/-- Jensen for a probability density, applied before any transition is squared; [BI-6.1]. -/
theorem norm_integral_sq_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (w : ℝ → ℝ) (b : ℝ → E) (hw : ∀
    y, 0 ≤ w y) (hi : Integrable w) (hm : ∫ y, w y = 1) (hb : Integrable (fun y => w y • b y)) (hb2 : Integrable (fun y => w y *
    ‖b y‖ ^ 2)) : ‖∫ y, w y • b y‖ ^ 2 ≤ ∫ y, w y * ‖b y‖ ^ 2 := by
  let A := ∫ y, w y * ‖b y‖
  have hbn : Integrable (fun y => w y * ‖b y‖) := by
    simpa only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw _)] using hb.norm
  -- Nonnegativity of the centered square is Jensen for the first heat probability density.
  have hvar := integral_nonneg (μ := (volume : Measure ℝ)) (fun y =>
    mul_nonneg (hw y) (sq_nonneg (‖b y‖ - A)))
  have heq (y : ℝ) : w y * (‖b y‖ - A) ^ 2 =
      w y * ‖b y‖ ^ 2 - 2 * A * (w y * ‖b y‖) + A ^ 2 * w y := by ring
  simp_rw [heq] at hvar
  have hsub : Integrable (fun y => w y * ‖b y‖ ^ 2 - 2 * A * (w y * ‖b y‖)) := hb2.sub (hbn.const_mul (2 * A))
  rw [integral_add hsub (hi.const_mul (A ^ 2)),
    integral_sub hb2 (hbn.const_mul (2 * A)), integral_const_mul, integral_const_mul, hm] at hvar
  have hn : ‖∫ y, w y • b y‖ ≤ A := by
    simpa only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw _)] using
      norm_integral_le_integral_norm (fun y => w y • b y)
  exact (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans (by dsimp only [A] at hvar ⊢; nlinarith only [hvar])
/-- Jensen acts only on the first heat transition; the remaining product is squared afterwards; [BI-6.1]. -/
theorem rhoK_integral_jensen {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (b : ℝ → E) (n : ℕ) (s t x :
    ℝ) (p : Fin n → ℝ × ℝ) (hb : Integrable (fun y => GreensCDRP.rhoK n s y t x p • b y)) (hb2 : Integrable (fun y =>
    GreensCDRP.rhoK n s y t x p * ‖b y‖ ^ 2)) : Integrable (fun y => GreensCDRP.rhoK n s y t x p) ∧ ‖∫ y, GreensCDRP.rhoK n s y t
    x p • b y‖ ^ 2 ≤ (∫ y, GreensCDRP.rhoK n s y t x p) * (∫ y, GreensCDRP.rhoK n s y t x p * ‖b y‖ ^ 2) := by
  refine ⟨by simpa only [zero_mul, Real.exp_zero, mul_one] using rhoK_exp_integrable n s t x 0 p, ?_⟩
  have hh (a z : ℝ) (ha : 0 < a) : (∫ y, GreensCDRP.heat a (z - y)) = 1 := by
    simpa only [zero_mul, zero_pow (by decide : 2 ≠ 0), zero_div, add_zero, Real.exp_zero, mul_one] using
      (heat_integral_exp a z 0 ha).2
  have hi (a z : ℝ) (ha : 0 < a) : Integrable (fun y => GreensCDRP.heat a (z - y)) := by
    simpa only [zero_mul, Real.exp_zero, mul_one] using (heat_integral_exp a z 0 ha).1
  cases n with
  | zero =>
    have hk (y : ℝ) : GreensCDRP.rhoK 0 s y t x p = GreensCDRP.heat (t - s) (x - y) := by
      simp [GreensCDRP.rhoK, Fin.snoc]
    simp_rw [hk] at hb hb2 ⊢
    by_cases ha : 0 < t - s
    · rw [hh _ _ ha, one_mul]
      exact norm_integral_sq_le _ b (fun y => GreensCDRP.HeatKernel.heat_nonneg _ _)
        (hi _ _ ha) (hh _ _ ha) hb hb2
    · simp only [GreensCDRP.HeatKernel.heat_eq_zero_of_nonpos (le_of_not_gt ha),
        zero_smul, zero_mul, integral_zero, norm_zero, zero_pow (by decide : 2 ≠ 0), le_refl]
  | succ n =>
    -- The first factor has mass one; the tail is independent of the initial endpoint.
    let a := (p 0).1 - s
    let z := (p 0).2
    let d := GreensCDRP.rhoK n (p 0).1 z t x (Fin.tail p)
    have hk (y : ℝ) : GreensCDRP.rhoK (n + 1) s y t x p = d * GreensCDRP.heat a (z - y) := by
      rw [← Fin.cons_self_tail p, rhoK_cons]; exact mul_comm _ _
    have he (y : ℝ) : GreensCDRP.rhoK (n + 1) s y t x p • b y = d • (GreensCDRP.heat a (z - y) • b y) := by
      rw [hk, mul_smul]
    simp_rw [he] at hb ⊢
    simp_rw [hk, mul_assoc] at hb2 ⊢
    rw [integral_smul, integral_const_mul, integral_const_mul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    by_cases hd : d = 0
    · simp only [hd, zero_pow (by decide : 2 ≠ 0), zero_mul, mul_zero, le_refl]
    by_cases ha : 0 < a
    · rw [hh _ _ ha, mul_one, ← mul_assoc, ← pow_two]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg d)
      exact norm_integral_sq_le _ b (fun y => GreensCDRP.HeatKernel.heat_nonneg _ _)
        (hi _ _ ha) (hh _ _ ha) ((integrable_smul_iff hd _).mp hb)
        ((integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hd) _).mp hb2)
    · simp only [GreensCDRP.HeatKernel.heat_eq_zero_of_nonpos (le_of_not_gt ha), zero_smul,
        zero_mul, integral_zero, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, le_refl]
/-- The Banach-valued endpoint integral is strongly measurable in all chronological noise coordinates; [BI-6.1]. -/
theorem stronglyMeasurable_rhoK_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (b : ℝ → E) (hb :
    StronglyMeasurable b) (hbound : ∀ y, ‖b y‖ ≤ Real.exp |y|) (n : ℕ) (s t x : ℝ) : (∀ p : Fin n → ℝ × ℝ, Integrable (fun y =>
    GreensCDRP.rhoK n s y t x p • b y)) ∧ StronglyMeasurable (fun p : Fin n → ℝ × ℝ => ∫ y, GreensCDRP.rhoK n s y t x p • b y) := by
  have hm : StronglyMeasurable (fun q : (Fin n → ℝ × ℝ) × ℝ =>
      GreensCDRP.rhoK n s q.2 t x q.1 • b q.2) :=
    (measurable_rhoK_comp n measurable_const measurable_snd measurable_const
      measurable_const measurable_fst).stronglyMeasurable.smul (hb.comp_measurable measurable_snd)
  exact ⟨fun p => rhoK_integrable b hb hbound n s t x p,
    hm.integral_prod_right'⟩
/-- The integrated majorant in [BI-6.1] is nonnegative and summable over all orders; its order-zero term is one. The proof uses the ratio test on even and odd indices separately. -/
theorem initialChaosMajorant_summable_provider (T : {a : ℝ // 0 < a}) : initialChaosMajorant T 0 = 1 ∧ (∀ n, 0 ≤ initialChaosMajorant T n) ∧
    Summable (initialChaosMajorant T) := by
  -- The ratio tends to zero on each parity subsequence.
  have hparity (j : ℕ) : Summable (fun k : ℕ => initialChaosMajorant T (2 * k + j)) := by
    apply summable_of_ratio_test_tendsto_lt_one (l := 0) (by norm_num)
      (Filter.Eventually.of_forall fun k => (initialChaosMajorant_pos T _).ne')
    have hratio (k : ℕ) :
        ‖initialChaosMajorant T (2 * (k + 1) + j)‖ /
          ‖initialChaosMajorant T (2 * k + j)‖ =
            T / 4 / ((k : ℝ) + (1 + (j : ℝ) / 2)) := by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (initialChaosMajorant_pos T _), abs_of_pos (initialChaosMajorant_pos T _)]
      rw [show 2 * (k + 1) + j = (2 * k + j) + 2 by omega, initialChaosMajorant_add_two]
      have hd : 1 + ((2 * k + j : ℕ) : ℝ) / 2 = (k : ℝ) + (1 + (j : ℝ) / 2) := by
        push_cast
        ring
      rw [hd, mul_div_cancel_left₀ _ (initialChaosMajorant_pos T _).ne']
    simp_rw [hratio]
    exact tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_right atTop (1 + (j : ℝ) / 2) tendsto_natCast_atTop_atTop)
  refine ⟨?_, fun n => (initialChaosMajorant_pos T n).le, ?_⟩
  · norm_num [initialChaosMajorant, Real.Gamma_one]
  · exact Summable.even_add_odd (by simpa only [Nat.add_zero] using hparity 0) (hparity 1)
/-- Integrate the Jensen majorant by squared heat transitions and chronological time gaps; [BI-6.1]. -/
theorem rhoK_jensen_exp_mass (n : ℕ) (s : ℝ) (T : {a : ℝ // 0 < a}) (x c : ℝ) : (∀ a (p : Fin n → ℝ × ℝ), Integrable (fun y =>
    GreensCDRP.rhoK n s y (s + T) x p * Real.exp (a * y))) ∧ (∫⁻ p : Fin n → ℝ × ℝ, ENNReal.ofReal ((∫ y, GreensCDRP.rhoK n s y (s
    + T) x p) * (∫ y, GreensCDRP.rhoK n s y (s + T) x p * Real.exp (2 * c * y)))) ≤ ENNReal.ofReal (Real.exp (2 * c * x + 2 * c ^
    2 * T) * initialChaosMajorant T n) := by
  refine ⟨fun a p => rhoK_exp_integrable n s (s + T) x a p, ?_⟩
  let Q := fun a (p : Fin n → ℝ × ℝ) =>
    ∫ y, GreensCDRP.rhoK n s y (s + T) x p * Real.exp (a * y)
  have hQ (a : ℝ) : Measurable (Q a) :=
    (((measurable_rhoK_comp n measurable_const measurable_snd measurable_const
      measurable_const measurable_fst).mul ((measurable_const.mul measurable_snd).exp)).stronglyMeasurable.integral_prod_right').measurable
  have hmass (p : Fin n → ℝ × ℝ) : (∫ y, GreensCDRP.rhoK n s y (s + T) x p) = Q 0 p := by
    simp only [Q, zero_mul, Real.exp_zero, mul_one]
  simp_rw [hmass]
  change (∫⁻ p, ENNReal.ofReal (Q 0 p * Q (2 * c) p)) ≤ _
  cases n with
  | zero =>
    -- Order zero has only the probability heat average, with no subsequent transitions.
    have hzero (a : ℝ) (p : Fin 0 → ℝ × ℝ) : Q a p = Real.exp (a * x + a ^ 2 * T / 2) := by
      have hk (y : ℝ) : GreensCDRP.rhoK 0 s y (s + T) x p = GreensCDRP.heat T (x - y) := by
        simp [GreensCDRP.rhoK, Fin.snoc]
      dsimp only [Q]; simp_rw [hk]; exact (heat_integral_exp T x a T.2).2
    simp_rw [hzero]
    rw [Measure.volume_pi_eq_dirac, lintegral_dirac, (initialChaosMajorant_summable_provider T).1]
    apply le_of_eq
    congr 1
    simp only [zero_mul, zero_pow (by decide : 2 ≠ 0), zero_div, add_zero, Real.exp_zero, one_mul, mul_one]
    congr 1
    ring
  | succ n =>
    -- Split the first time-space coordinate; the remaining factors are all squared.
    let t : ℝ := s + T
    let F := fun q : (ℝ × ℝ) × (Fin n → ℝ × ℝ) =>
      ENNReal.ofReal (Q 0 (Fin.cons q.1 q.2) * Q (2 * c) (Fin.cons q.1 q.2))
    have hF : Measurable F :=
      (((hQ 0).mul (hQ (2 * c))).ennreal_ofReal).comp (measurePreserving_cons n).measurable
    have hm : Measurable (fun p => ENNReal.ofReal (Q 0 p * Q (2 * c) p)) :=
      ((hQ 0).mul (hQ (2 * c))).ennreal_ofReal
    rw [← (measurePreserving_cons n).lintegral_comp hm]
    change (∫⁻ q, F q) ≤ _
    rw [show (volume : Measure ((ℝ × ℝ) × (Fin n → ℝ × ℝ))) = volume.prod volume from rfl,
      lintegral_prod _ hF.aemeasurable, show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
      lintegral_prod _ hF.lintegral_prod_right.aemeasurable]
    have hout (r : ℝ) (hr : r ∉ Ioo s t) (z : ℝ) (p : Fin n → ℝ × ℝ) : F ((r, z), p) = 0 := by
      dsimp only [F, Q]
      rw [(rhoK_cons_integral_exp n s t x r z 0 p).2]
      by_cases hsr : s < r
      · rw [ite_eq_left hsr, rhoK_zero_of_end_le_start n r z t x p
          (le_of_not_gt fun hrt => hr ⟨hsr, hrt⟩), mul_zero, zero_mul, ENNReal.ofReal_zero]
      · rw [ite_eq_right hsr, zero_mul, ENNReal.ofReal_zero]
    have hsupp : Function.support (fun r : ℝ => ∫⁻ z, ∫⁻ p, F ((r, z), p)) ⊆ Ioo s t := by
      intro r hr; by_contra hn; apply hr
      simp_rw [hout r hn]; simp only [lintegral_zero]
    rw [← setLIntegral_eq_of_support_subset hsupp]
    let C := Real.exp (2 * c * x + 2 * c ^ 2 * T) /
      ((2 : ℝ) ^ (n + 1) * Real.Gamma (((n : ℝ) + 1) / 2))
    have hC : 0 ≤ C := by dsimp [C]; positivity
    have hinner (r : ℝ) (hr : r ∈ Ioo s t) : (∫⁻ z, ∫⁻ p, F ((r, z), p)) ≤
        ENNReal.ofReal C * ENNReal.ofReal ((t - r) ^ ((n : ℝ) / 2 - 1 / 2)) := by
      have hpoint (z : ℝ) (p : Fin n → ℝ × ℝ) : F ((r, z), p) =
          ENNReal.ofReal (Real.exp (2 * c ^ 2 * (r - s))) *
            ENNReal.ofReal (GreensCDRP.rhoK n r z t x p ^ 2 * Real.exp (2 * c * z)) := by
        dsimp only [F, Q]
        rw [(rhoK_cons_integral_exp n s t x r z 0 p).2,
          (rhoK_cons_integral_exp n s t x r z (2 * c) p).2]
        simp only [ite_eq_left hr.1]
        simp only [zero_mul, zero_pow (by decide : 2 ≠ 0), zero_div, add_zero, Real.exp_zero, one_mul]
        rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]
        congr 1
        rw [show 2 * c * z + (2 * c) ^ 2 * (r - s) / 2 =
          2 * c ^ 2 * (r - s) + 2 * c * z by ring, Real.exp_add]
        ring
      simp_rw [hpoint, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      -- Half-time spatial variances add before the chronological beta integral.
      rw [lintegral_rhoK_tail_exp n r t x c hr.2, ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
      have he : Real.exp (2 * c ^ 2 * (r - s)) ≤
          Real.exp (c ^ 2 * T) * Real.exp (c ^ 2 * (r - s)) := by
        rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
        have hrt : r - s ≤ (T : ℝ) := by dsimp [t] at hr; linarith only [hr.2]
        nlinarith only [mul_le_mul_of_nonneg_left hrt (sq_nonneg c)]
      let A := (Real.sqrt Real.pi / ((2 : ℝ) ^ n * Real.Gamma (((n : ℝ) + 1) / 2)) *
        (t - r) ^ ((n : ℝ) / 2)) * ((2 * Real.sqrt (Real.pi * (t - r)))⁻¹ *
          Real.exp (2 * c * x + c ^ 2 * (t - r)))
      change ENNReal.ofReal (Real.exp (2 * c ^ 2 * (r - s)) * A) ≤ _
      have htr : 0 < t - r := sub_pos.mpr hr.2
      have hA : 0 ≤ A := by dsimp [A]; positivity
      calc
        _ ≤ ENNReal.ofReal (Real.exp (c ^ 2 * T) *
            (Real.exp (c ^ 2 * (r - s)) * A)) := by
          apply ENNReal.ofReal_le_ofReal
          simpa only [mul_assoc] using mul_le_mul_of_nonneg_right he hA
        _ = _ := by
          dsimp only [A]
          rw [rhoK_tail_prefactor n s t x c r hr, ← mul_assoc]
          have hc : Real.exp (c ^ 2 * T) *
              (Real.exp (2 * c * x + c ^ 2 * (t - s)) /
                ((2 : ℝ) ^ (n + 1) * Real.Gamma (((n : ℝ) + 1) / 2))) = C := by
            dsimp [C, t]; rw [add_sub_cancel_left, ← mul_div_assoc, ← Real.exp_add]
            congr 2; ring
          rw [hc, ENNReal.ofReal_mul hC]
    -- The final first-time integral gives Gamma(1+n/2), with the initial gap left unsquared.
    apply le_trans (setLIntegral_mono' measurableSet_Ioo hinner)
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hm := integrated_initial_gamma_factor n s T
    rw [← ofReal_integral_eq_lintegral_ofReal hm.1
      (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
          exact Real.rpow_nonneg (sub_pos.mpr hr.2).le _), ← ENNReal.ofReal_mul hC]
    apply le_of_eq; congr 1
    calc
      C * _ = Real.exp (2 * c * x + 2 * c ^ 2 * T) *
          ((1 / ((2 : ℝ) ^ (n + 1) * Real.Gamma (((n : ℝ) + 1) / 2))) *
            (∫ r in Ioo s (s + T), (s + T - r) ^ ((n : ℝ) / 2 - 1 / 2))) := by dsimp [C, t]; ring
      _ = _ := by rw [hm.2]; rfl
/-- The square root of the Jensen majorant is in joint kernel L²; [BI-6.1]. -/
theorem rhoK_jensen_majorant (n : ℕ) (s : ℝ) (T : {a : ℝ // 0 < a}) (x : ℝ) : let Q := fun c (p : Fin n → ℝ × ℝ) => ∫ y, GreensCDRP.rhoK n s y (s + T) x p * Real.exp (c * y)
    let M := fun p => Q 0 p * (Q 2 p + Q (-2) p)
    (∀ c (p : Fin n → ℝ × ℝ), Integrable (fun y => GreensCDRP.rhoK n s y (s + T) x p * Real.exp (c * y))) ∧
    MemLp (fun p => Real.sqrt (M p)) 2 volume ∧
      (∫⁻ p, ENNReal.ofReal (M p)) ≤
        ENNReal.ofReal (4 * Real.exp (2 * T) * Real.exp (2 * |x|) * initialChaosMajorant T n) := by
  intro Q M
  refine ⟨fun c p => rhoK_exp_integrable n s (s + T) x c p, ?_⟩
  have hQ (c : ℝ) : Measurable (Q c) :=
    (((measurable_rhoK_comp n measurable_const measurable_snd measurable_const
      measurable_const measurable_fst).mul ((measurable_const.mul measurable_snd).exp)).stronglyMeasurable.integral_prod_right').measurable
  have hp (c : ℝ) (p : Fin n → ℝ × ℝ) : 0 ≤ Q c p :=
    integral_nonneg fun y => mul_nonneg (GreensCDRP.rhoK_nonneg _ _ _ _ _ _) (Real.exp_nonneg _)
  have hM : Measurable M := (hQ 0).mul ((hQ 2).add (hQ (-2)))
  have hMp (p : Fin n → ℝ × ℝ) : 0 ≤ M p := mul_nonneg (hp 0 p) (add_nonneg (hp 2 p) (hp (-2) p))
  -- Tonelli integrates the squared transitions before the final remaining-time power.
  have hlin : (∫⁻ p, ENNReal.ofReal (M p)) ≤
      ENNReal.ofReal (4 * Real.exp (2 * T) * Real.exp (2 * |x|) * initialChaosMajorant T n) := by
    have he (p : Fin n → ℝ × ℝ) : ENNReal.ofReal (M p) =
        ENNReal.ofReal (Q 0 p * Q 2 p) + ENNReal.ofReal (Q 0 p * Q (-2) p) := by
      dsimp only [M]
      rw [mul_add, ENNReal.ofReal_add (mul_nonneg (hp 0 p) (hp 2 p)) (mul_nonneg (hp 0 p) (hp (-2) p))]
    simp_rw [he]
    rw [lintegral_add_left (show Measurable (fun p => ENNReal.ofReal (Q 0 p * Q 2 p)) from
      ((hQ 0).mul (hQ 2)).ennreal_ofReal) _]
    have h1 := (rhoK_jensen_exp_mass n s T x 1).2
    have h2 := (rhoK_jensen_exp_mass n s T x (-1)).2
    simp only [Q, zero_mul, Real.exp_zero, mul_one] at *
    have hj := (initialChaosMajorant_summable_provider T).2.1 n
    norm_num only [one_pow, one_mul, neg_one_sq, mul_neg_one, mul_one] at h1 h2
    apply (add_le_add h1 h2).trans
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have he1 : Real.exp (2 * x + 2 * T) ≤ Real.exp (2 * T) * Real.exp (2 * |x|) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith only [le_abs_self x])
    have he2 : Real.exp (-2 * x + 2 * T) ≤ Real.exp (2 * T) * Real.exp (2 * |x|) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith only [neg_le_abs x])
    norm_num only [one_pow, one_mul, neg_one_sq, mul_neg_one, neg_mul] at *
    nlinarith only [mul_le_mul_of_nonneg_right he1 hj, mul_le_mul_of_nonneg_right he2 hj,
      mul_nonneg (mul_nonneg (Real.exp_nonneg (2 * T)) (Real.exp_nonneg (2 * |x|))) hj]
  refine ⟨?_, hlin⟩
  apply (memLp_two_iff_integrable_sq (hM.sqrt.aestronglyMeasurable)).mpr
  have he : (fun p => Real.sqrt (M p) ^ 2) = M := funext fun p => Real.sq_sqrt (hMp p)
  rw [he]
  refine ⟨hM.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hMp)]
  exact lt_of_le_of_lt hlin ENNReal.ofReal_lt_top
/-- Jensen dominates the squared first heat average by the heat average of the second-moment envelope; [BI-6.1]. -/
theorem rhoK_integral_jensen_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (b : ℝ → E) (hb :
    StronglyMeasurable b) (hbound : ∀ y, ‖b y‖ ≤ Real.exp |y|) (n : ℕ) (s : ℝ) (T : {a : ℝ // 0 < a}) (x : ℝ) (p : Fin n → ℝ × ℝ)
    : (∀ c, Integrable (fun y => GreensCDRP.rhoK n s y (s + T) x p * Real.exp (c * y))) ∧ Integrable (fun y => GreensCDRP.rhoK n s
    y (s + T) x p • b y) ∧ ‖∫ y, GreensCDRP.rhoK n s y (s + T) x p • b y‖ ^ 2 ≤ (∫ y, GreensCDRP.rhoK n s y (s + T) x p * Real.exp
    (0 * y)) * ((∫ y, GreensCDRP.rhoK n s y (s + T) x p * Real.exp (2 * y)) + ∫ y, GreensCDRP.rhoK n s y (s + T) x p * Real.exp
    (-2 * y)) := by
  refine ⟨fun c => rhoK_exp_integrable n s (s + T) x c p, rhoK_integrable b hb hbound n s (s + T) x p, ?_⟩
  have hs (y : ℝ) : ‖b y‖ ^ 2 ≤ Real.exp (2 * y) + Real.exp (-2 * y) := by
    apply (pow_le_pow_left₀ (norm_nonneg _) (hbound y) 2).trans
    calc
      Real.exp |y| ^ 2 = Real.exp (2 * |y|) := (Real.exp_nat_mul |y| 2).symm
      _ ≤ _ := exp_abs_le 2 y
  have hb2 : Integrable (fun y => GreensCDRP.rhoK n s y (s + T) x p * ‖b y‖ ^ 2) := by
    simpa only [smul_eq_mul] using rhoK_integrable_of_bound (fun y => ‖b y‖ ^ 2) (hb.norm.pow 2) 2
      (fun y => by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖b y‖)]; exact hs y) n s (s + T) x p
  apply (rhoK_integral_jensen b n s (s + T) x p (rhoK_integrable b hb hbound n s (s + T) x p) hb2).2.trans
  have hp0 : 0 ≤ ∫ y, GreensCDRP.rhoK n s y (s + T) x p := integral_nonneg fun y => GreensCDRP.rhoK_nonneg _ _ _ _ _ _
  have hm := integral_mono hb2 ((rhoK_exp_integrable n s (s + T) x 2 p).add (rhoK_exp_integrable n s (s + T) x (-2) p))
    (fun y => by simpa only [Pi.add_apply, mul_add] using mul_le_mul_of_nonneg_left (hs y) (GreensCDRP.rhoK_nonneg n s y (s + T) x p))
  simp only [Pi.add_apply] at hm
  rw [integral_add (rhoK_exp_integrable n s (s + T) x 2 p) (rhoK_exp_integrable n s (s + T) x (-2) p)] at hm
  simpa only [zero_mul, Real.exp_zero, mul_one] using mul_le_mul_of_nonneg_left hm hp0

private theorem abs_exp_sub_le (u v : ℝ) :
    |Real.exp u - Real.exp v| ≤ |u - v| * (Real.exp u + Real.exp v) := by
  have h (a b : ℝ) (hab : a ≤ b) :
      Real.exp b - Real.exp a ≤ (b - a) * (Real.exp a + Real.exp b) := by
    have he := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (a - b)) (Real.exp_nonneg b)
    rw [← Real.exp_add, add_sub_cancel] at he
    nlinarith only [he, mul_nonneg (sub_nonneg.mpr hab) (Real.exp_nonneg a)]
  by_cases huv : u ≤ v
  · rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_exp.mpr huv)),
      abs_of_nonpos (sub_nonpos.mpr huv)]
    simpa only [neg_sub, add_comm] using h u v huv
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (le_of_not_ge huv))),
      abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge huv))]
    simpa only [add_comm] using h v u (le_of_not_ge huv)

/-- The exponential-difference inequality and Gaussian fourth moments bound the
squared difference of two exponentials, by Cauchy–Schwarz; [BI-6.1]. -/
theorem integral_sq_sub_exp_isonormal_le {H Ω : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [MeasurableSpace Ω] (P : Measure Ω) (W : H → Ω → ℝ)
    (hW : GaussianAnalysis.IsIsonormalProcess P W) :
    ∃ C : ℝ, 0 < C ∧ ∀ h g : H,
      Integrable (fun ω => (Real.exp (W h ω) - Real.exp (W g ω)) ^ 2) P ∧
      (∫ ω, (Real.exp (W h ω) - Real.exp (W g ω)) ^ 2 ∂P) ≤
        Real.sqrt (C * ‖h - g‖ ^ 4) *
          Real.sqrt (8 * (Real.exp (8 * ‖h‖ ^ 2) + Real.exp (8 * ‖g‖ ^ 2))) := by
  have : IsProbabilityMeasure P := hW.2.1.isProbabilityMeasure
  have : ENNReal.HolderTriple 4 4 2 := ⟨by
    apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
    norm_num [ENNReal.toReal_add]⟩
  obtain ⟨C, hC, hmoment⟩ := GaussianAnalysis.gaussianReal_abs_rpow_moment_le 4 (by norm_num)
  -- Every fixed Gaussian coordinate has variance equal to the squared test norm.
  have hfour (h : H) : (∫ ω, W h ω ^ 4 ∂P) ≤ C * ‖h‖ ^ 4 := by
    have hv : Var[W h; P] = ‖h‖ ^ 2 := by
      rw [variance_of_integral_eq_zero (hW.1 h).aemeasurable (hW.2.2.1 h).2]
      simpa only [show 1 + 1 = (2 : ℕ) from rfl, sq, real_inner_self_eq_norm_sq] using
        (hW.2.2.2.2 h h).2
    have hlaw : HasLaw (W h) (gaussianReal 0 (‖h‖ ^ 2).toNNReal) P :=
      ⟨(hW.1 h).aemeasurable, by rw [(hW.2.1.hasGaussianLaw_eval h).map_eq_gaussianReal,
        (hW.2.2.1 h).2, hv]⟩
    have hm := hmoment 0 (‖h‖ ^ 2).toNNReal
    have hi := hlaw.integral_comp hm.1.aestronglyMeasurable
    have habs (z : ℝ) : |z| ^ (4 : ℝ) = z ^ 4 := by
      rw [Real.rpow_ofNat, (by decide : Even 4).pow_abs]
    simp_rw [habs] at hi hm
    simp only [Function.comp_def] at hi
    rw [hi]
    apply hm.2.trans_eq
    rw [Real.coe_toNNReal _ (sq_nonneg _), zero_pow (by decide : (4 : ℕ) ≠ 0),
      add_zero, show (4 : ℝ) / 2 = 2 by norm_num, Real.rpow_two]
    ring
  have hexp (h : H) (a : ℝ) : Integrable (fun ω => Real.exp (a * W h ω)) P ∧
      (∫ ω, Real.exp (a * W h ω) ∂P) = Real.exp (a ^ 2 * ‖h‖ ^ 2 / 2) := by
    simpa only [Fin.sum_univ_one, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] using
      GaussianAnalysis.integral_exp_sum_isonormal_provider P W hW 1 (fun _ => a) (fun _ => h)
  have hmem (h : H) : MemLp (fun ω => Real.exp (W h ω)) 4 P := by
    apply (integrable_norm_rpow_iff (p := 4) ((hW.1 h).exp.aestronglyMeasurable)
      (by norm_num) (by norm_num)).mp
    simpa only [ENNReal.toReal_ofNat, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
      Real.rpow_ofNat, ← Real.exp_nat_mul, Nat.cast_ofNat] using (hexp h 4).1
  refine ⟨C, hC, ?_⟩
  intro h g
  let A := fun ω => (W h ω - W g ω) ^ 2
  let B := fun ω => (Real.exp (W h ω) + Real.exp (W g ω)) ^ 2
  have hA : MemLp A 2 P := by
    have hm := ((hW.2.1.hasGaussianLaw_eval h).memLp (p := 4) (by norm_num)).sub
      ((hW.2.1.hasGaussianLaw_eval g).memLp (p := 4) (by norm_num))
    simpa only [A, pow_two, Pi.sub_apply] using hm.fun_mul hm
  have hB : MemLp B 2 P := by
    simpa only [B, pow_two, Pi.add_apply] using
      ((hmem h).add (hmem g)).fun_mul ((hmem h).add (hmem g))
  have hdiff : Integrable (fun ω => (Real.exp (W h ω) - Real.exp (W g ω)) ^ 2) P := by
    exact ((hmem h).sub (hmem g)).mono_exponent (by norm_num) |>.integrable_sq
  refine ⟨hdiff, ?_⟩
  have hpoint (ω : Ω) : (Real.exp (W h ω) - Real.exp (W g ω)) ^ 2 ≤ A ω * B ω := by
    have he := pow_le_pow_left₀ (abs_nonneg _) (abs_exp_sub_le (W h ω) (W g ω)) 2
    simpa only [sq_abs, mul_pow, A, B] using he
  -- The first factor is the fourth moment of the Gaussian difference.
  have hAm : (∫ ω, A ω ^ 2 ∂P) ≤ C * ‖h - g‖ ^ 4 := by
    have he : (fun ω => A ω ^ 2) =ᵐ[P] fun ω => W (h - g) ω ^ 4 := by
      filter_upwards [hW.2.2.2.1 1 (-1) h g] with ω hω
      simp only [one_smul, neg_one_smul, ← sub_eq_add_neg, one_mul, neg_one_mul] at hω
      dsimp only [A]
      rw [hω]
      ring
    exact (integral_congr_ae he).trans_le (hfour (h - g))
  -- The second factor is bounded by fourth exponential moments.
  have hBm : (∫ ω, B ω ^ 2 ∂P) ≤
      8 * (Real.exp (8 * ‖h‖ ^ 2) + Real.exp (8 * ‖g‖ ^ 2)) := by
    calc
      _ ≤ ∫ ω, 8 * (Real.exp (4 * W h ω) + Real.exp (4 * W g ω)) ∂P := by
        apply integral_mono hB.integrable_sq (((hexp h 4).1.add (hexp g 4).1).const_mul 8)
        intro ω
        dsimp only [B]
        have he := add_pow_le (Real.exp_nonneg (W h ω)) (Real.exp_nonneg (W g ω)) 4
        norm_num only [show 4 - 1 = (3 : ℕ) from rfl, show (2 : ℝ) ^ 3 = 8 by norm_num] at he
        simpa only [← pow_mul, ← Real.exp_nat_mul, Nat.cast_ofNat, Pi.add_apply] using he
      _ = _ := by rw [integral_const_mul, integral_add (hexp h 4).1 (hexp g 4).1,
          (hexp h 4).2, (hexp g 4).2]; congr 2 <;> congr 1 <;> ring
  -- Cauchy–Schwarz separates the two fourth moments.
  have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg (p := 2) (q := 2)
    Real.HolderConjugate.two_two (ae_of_all _ fun ω => sq_nonneg (W h ω - W g ω))
    (ae_of_all _ fun ω => sq_nonneg (Real.exp (W h ω) + Real.exp (W g ω)))
    (by simpa only [ENNReal.ofReal_ofNat] using hA)
    (by simpa only [ENNReal.ofReal_ofNat] using hB)
  norm_num only [Real.rpow_two, one_div, ← Real.sqrt_eq_rpow] at hcs
  exact (integral_mono hdiff (hA.integrable_mul hB) hpoint).trans
    (hcs.trans (mul_le_mul (Real.sqrt_le_sqrt hAm) (Real.sqrt_le_sqrt hBm)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))

end KPZInvariance
