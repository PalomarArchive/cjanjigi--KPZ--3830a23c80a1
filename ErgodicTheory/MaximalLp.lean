module

public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.MeasureTheory.Integral.Prod
public import ErgodicTheory.MaximalWeak
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! Half-threshold integration and the strong maximal inequality for the independent lattice input to `lm:Bus54`. -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace ErgodicTheory

/-- Power integration on a positive interval, used in the independent lattice input to `lm:Bus54`. -/
theorem lintegral_rpow_Ioo_zero {R r : ℝ} (hR : 0 ≤ R) (hr : -1 < r) :
    (∫⁻ t : ℝ in Ioo 0 R, ENNReal.ofReal (t ^ r)) =
      ENNReal.ofReal (R ^ (r + 1) / (r + 1)) := by
  have hi : IntegrableOn (fun t : ℝ => t ^ r) (Ioo 0 R) volume :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hR).mp
      (intervalIntegral.intervalIntegrable_rpow' hr)
  rw [← ofReal_integral_eq_lintegral_ofReal hi]
  · rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hR,
      integral_rpow (Or.inl hr), Real.zero_rpow (by linarith : r + 1 ≠ 0),
      sub_zero]
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact Real.rpow_nonneg ht.1.le _

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Tonelli and power integration for the half-threshold tail in the independent lattice input to `lm:Bus54`. -/
theorem lintegral_half_threshold
    (μ : Measure Ω) [SFinite μ] (h : Ω → ℝ) (hm : Measurable h)
    (h0 : ∀ ω, 0 ≤ h ω) {a : ℝ} (ha : 1 < a) :
    (∫⁻ t : ℝ in Ioi 0,
      (∫⁻ ω in {x | t / 2 < h x}, ENNReal.ofReal (h ω) ∂μ) *
        ENNReal.ofReal (t ^ (a - 2))) =
      ∫⁻ ω, ENNReal.ofReal (h ω) *
        ENNReal.ofReal ((2 * h ω) ^ (a - 1) / (a - 1)) ∂μ := by
  let F : ℝ → Ω → ℝ≥0∞ := fun t ω =>
    {x | t / 2 < h x}.indicator (fun x => ENNReal.ofReal (h x)) ω *
      ENNReal.ofReal (t ^ (a - 2))
  have hF : Measurable (Function.uncurry F) := by
    exact ((hm.comp measurable_snd).ennreal_ofReal.indicator
      (measurableSet_lt (measurable_fst.div_const 2) (hm.comp measurable_snd))).mul
        (measurable_fst.pow_const _).ennreal_ofReal
  -- The joint nonnegative kernel permits exchanging the two integrals.
  have hswap := lintegral_lintegral_swap
    (μ := volume.restrict (Ioi (0 : ℝ))) (ν := μ) hF.aemeasurable
  have hleft : (∫⁻ t : ℝ in Ioi 0,
      (∫⁻ ω in {x | t / 2 < h x}, ENNReal.ofReal (h ω) ∂μ) *
        ENNReal.ofReal (t ^ (a - 2))) =
      ∫⁻ t : ℝ in Ioi 0, ∫⁻ ω, F t ω ∂μ := by
    apply lintegral_congr
    intro t
    rw [← lintegral_indicator (measurableSet_lt measurable_const hm),
      ← lintegral_mul_const _ (hm.ennreal_ofReal.indicator
        (measurableSet_lt measurable_const hm))]
  rw [hleft, hswap]
  apply lintegral_congr
  intro ω
  -- The remaining threshold interval is precisely between zero and twice h.
  have heq : (fun t => F t ω) =
      (fun t => ENNReal.ofReal (h ω) *
        (Iio (2 * h ω)).indicator (fun t : ℝ => ENNReal.ofReal (t ^ (a - 2))) t) := by
    funext t
    dsimp [F]
    have ht : t / 2 < h ω ↔ t < 2 * h ω := by constructor <;> intro ht <;> linarith
    by_cases ht' : t < 2 * h ω
    · simp only [ht, ht', Set.mem_ofPred_eq, Set.mem_Iio, Set.indicator_of_mem]
    · simp only [Set.indicator_apply, Set.mem_ofPred_eq, Set.mem_Iio, ht, ht',
        ite_false, zero_mul, mul_zero]
  rw [heq, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio]
  have hinter : Iio (2 * h ω) ∩ Ioi 0 = Ioo 0 (2 * h ω) := by
    ext t; simp only [mem_inter_iff, mem_Iio, mem_Ioi, mem_Ioo, and_comm]
  rw [hinter, lintegral_rpow_Ioo_zero (mul_nonneg (by norm_num) (h0 ω)) (by linarith)]
  simp only [show a - 2 + 1 = a - 1 by ring]

private theorem half_threshold_constant {x a : ℝ} (hx : 0 ≤ x) (ha : 1 < a) :
    (2 * a) * (x * ((2 * x) ^ (a - 1) / (a - 1))) =
      (2 ^ a * a / (a - 1)) * x ^ a := by
  by_cases hx0 : x = 0
  · subst x
    simp only [mul_zero, zero_mul, Real.zero_rpow (by linarith : a ≠ 0)]
  · rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hx,
      Real.rpow_sub_one (by norm_num : (2 : ℝ) ≠ 0), Real.rpow_sub_one hx0]
    field_simp

/-- The integrated tail has the strong maximal constant in the independent lattice input to `lm:Bus54`. -/
theorem lintegral_half_threshold_constant
    (μ : Measure Ω) [SFinite μ] (h : Ω → ℝ) (hm : Measurable h)
    (h0 : ∀ ω, 0 ≤ h ω) {a : ℝ} (ha : 1 < a) :
    ENNReal.ofReal (2 * a) * (∫⁻ t : ℝ in Ioi 0,
      (∫⁻ ω in {x | t / 2 < h x}, ENNReal.ofReal (h ω) ∂μ) *
        ENNReal.ofReal (t ^ (a - 2))) =
      ENNReal.ofReal ((2 : ℝ) ^ a * a / (a - 1)) *
        ∫⁻ ω, ENNReal.ofReal (h ω) ^ a ∂μ := by
  rw [lintegral_half_threshold μ h hm h0 ha,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro ω
  rw [ENNReal.ofReal_rpow_of_nonneg (h0 ω) (by linarith)]
  rw [← ENNReal.ofReal_mul (h0 ω),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * a),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ (2 : ℝ) ^ a * a / (a - 1))]
  exact congrArg ENNReal.ofReal (half_threshold_constant (h0 ω) ha)

end ErgodicTheory
end

open MeasureTheory Set
open scoped ENNReal BigOperators

noncomputable section

namespace ErgodicTheory

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The forward maximal average in the independent lattice input to `lm:Bus54`. -/
noncomputable def forwardMax (T : Ω → Ω) (h : Ω → ℝ) (ω : Ω) : ℝ≥0∞ :=
  ⨆ n : ℕ, ENNReal.ofReal (orbitAverage T h n ω)

/-- The forward maximal average is measurable; independent lattice input to `lm:Bus54`. -/
theorem measurable_forwardMax (T : Ω → Ω) (hT : Measurable T)
    (h : Ω → ℝ) (hm : Measurable h) : Measurable (forwardMax T h) := by
  exact Measurable.iSup (fun n => (measurable_orbitAverage T hT h hm n).ennreal_ofReal)

omit [MeasurableSpace Ω] in
/-- Above a positive threshold, the maximal event is a countable union of
average events; independent lattice input to `lm:Bus54`. -/
theorem forwardMax_gt_iff (T : Ω → Ω) (h : Ω → ℝ)
    {t : ℝ} (ht : 0 ≤ t) (ω : Ω) :
    ENNReal.ofReal t < forwardMax T h ω ↔ ∃ n, t < orbitAverage T h n ω := by
  simp only [forwardMax, lt_iSup_iff, ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht]

omit [MeasurableSpace Ω] in
/-- Removing values at most half the threshold loses at most half the
threshold in an orbit average; independent lattice input to `lm:Bus54`. -/
theorem orbitAverage_half_threshold (T : Ω → Ω) (h : Ω → ℝ)
    {t : ℝ} (ht : 0 ≤ t) (n : ℕ) (ω : Ω) :
    orbitAverage T h n ω ≤ t / 2 +
      orbitAverage T ({x | t / 2 < h x}.indicator h) n ω := by
  classical
  have hpoint (x : Ω) : h x ≤ t / 2 + {x | t / 2 < h x}.indicator h x := by
    by_cases hx : t / 2 < h x
    · rw [Set.indicator_of_mem (show x ∈ {x | t / 2 < h x} from hx)]
      linarith only [ht]
    · rw [Set.indicator_of_notMem (show x ∉ {x | t / 2 < h x} from hx)]
      simpa only [add_zero] using le_of_not_gt hx
  have hsum := Finset.sum_le_sum (s := Finset.range (n + 1))
    (fun j _ => hpoint (T^[j] ω))
  have hn : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  unfold orbitAverage
  have hbound := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hn.le)
  simpa only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, mul_add, ← mul_assoc, inv_mul_cancel₀ hn.ne', one_mul] using hbound

/-- The half-threshold truncation sharpens the weak maximal estimate;
independent lattice input to `lm:Bus54`. -/
theorem forwardMax_tail_half
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (T : Ω ≃ᵐ Ω) (hT : MeasurePreserving T μ μ)
    (h : Ω → ℝ) (hm : Measurable h) (hi : Integrable h μ)
    (h0 : ∀ ω, 0 ≤ h ω) {t : ℝ} (ht : 0 < t) :
    μ {ω | ENNReal.ofReal t < forwardMax T h ω} ≤
      ENNReal.ofReal ((t / 2)⁻¹ *
        ∫ ω, {x | t / 2 < h x}.indicator h ω ∂μ) := by
  have hset : MeasurableSet {x | t / 2 < h x} :=
    measurableSet_lt measurable_const hm
  -- A large average forces the truncated average above half the threshold.
  have hsub : {ω | ENNReal.ofReal t < forwardMax T h ω} ⊆
      {ω | ∃ n, t / 2 < orbitAverage T ({x | t / 2 < h x}.indicator h) n ω} := by
    intro ω hω
    obtain ⟨n, hn⟩ := (forwardMax_gt_iff T h ht.le ω).mp hω
    refine ⟨n, ?_⟩
    have hsplit := orbitAverage_half_threshold T h ht.le n ω
    linarith only [hn, hsplit]
  -- Apply the weak inequality to the integrable truncation.
  exact (measure_mono hsub).trans
    (weak_maximal μ T hT _ (hm.indicator hset) (hi.indicator hset)
      (fun ω => Set.indicator_nonneg (fun x _ => h0 x) ω) (half_pos ht))

/-- The layer-cake estimate for a finite measurable function below the forward
maximum; independent lattice input to `lm:Bus54`. -/
theorem maximal_moment_of_le
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (T : Ω ≃ᵐ Ω) (hT : MeasurePreserving T μ μ)
    (h : Ω → ℝ) (hm : Measurable h) (hi : Integrable h μ)
    (h0 : ∀ ω, 0 ≤ h ω) (a : ℝ) (ha : 1 < a)
    (f : Ω → ℝ) (hf : Measurable f) (hf0 : ∀ ω, 0 ≤ f ω)
    (hfle : ∀ ω, ENNReal.ofReal (f ω) ≤ forwardMax T h ω) :
    (∫⁻ ω, ENNReal.ofReal (f ω) ^ a ∂μ) ≤
      ENNReal.ofReal ((2 : ℝ) ^ a * a / (a - 1)) *
        ∫⁻ ω, ENNReal.ofReal (h ω) ^ a ∂μ := by
  have ha0 : 0 < a := lt_trans zero_lt_one ha
  -- The weak inequality controls each layer of the finite function.
  have htail (t : ℝ) (ht : 0 < t) :
      μ {ω | t < f ω} ≤ ENNReal.ofReal ((t / 2)⁻¹) *
        ∫⁻ ω in {x | t / 2 < h x}, ENNReal.ofReal (h ω) ∂μ := by
    have hsub : {ω | t < f ω} ⊆ {ω | ENNReal.ofReal t < forwardMax T h ω} := by
      intro ω hω
      exact lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht.le).mpr hω)
        (hfle ω)
    have hb := (measure_mono hsub).trans (forwardMax_tail_half μ T hT h hm hi h0 ht)
    rw [ENNReal.ofReal_mul (by positivity),
      integral_indicator (measurableSet_lt measurable_const hm),
      ofReal_integral_eq_lintegral_ofReal hi.restrict
        (Filter.Eventually.of_forall h0)] at hb
    exact hb
  simp_rw [ENNReal.ofReal_rpow_of_nonneg (hf0 _) ha0.le]
  rw [lintegral_rpow_eq_lintegral_meas_lt_mul μ
    (Filter.Eventually.of_forall hf0) hf.aemeasurable ha0]
  calc
    _ ≤ ENNReal.ofReal a * ∫⁻ t : ℝ in Ioi 0,
        (ENNReal.ofReal ((t / 2)⁻¹) *
          ∫⁻ ω in {x | t / 2 < h x}, ENNReal.ofReal (h ω) ∂μ) *
            ENNReal.ofReal (t ^ (a - 1)) := by
      apply mul_le_mul le_rfl _ zero_le zero_le
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht : 0 < t := ht
      exact mul_le_mul (htail t ht) le_rfl zero_le zero_le
    _ = ENNReal.ofReal (2 * a) * ∫⁻ t : ℝ in Ioi 0,
        (∫⁻ ω in {x | t / 2 < h x}, ENNReal.ofReal (h ω) ∂μ) *
          ENNReal.ofReal (t ^ (a - 2)) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht : 0 < t := ht
      have hweight : a * ((t / 2)⁻¹ * t ^ (a - 1)) =
          (2 * a) * t ^ (a - 2) := by
        rw [show a - 1 = (a - 2) + 1 by ring, Real.rpow_add_one ht.ne']
        field_simp [ht.ne']
      calc
        _ = (ENNReal.ofReal a * (ENNReal.ofReal ((t / 2)⁻¹) *
            ENNReal.ofReal (t ^ (a - 1)))) *
              (∫⁻ ω in {x | t / 2 < h x}, ENNReal.ofReal (h ω) ∂μ) := by
          ac_rfl
        _ = (ENNReal.ofReal (2 * a) * ENNReal.ofReal (t ^ (a - 2))) *
              (∫⁻ ω in {x | t / 2 < h x}, ENNReal.ofReal (h ω) ∂μ) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul ha0.le,
            hweight, ENNReal.ofReal_mul (by positivity)]
        _ = _ := by ac_rfl
    _ = _ := lintegral_half_threshold_constant μ h hm h0 ha

/-- The strong forward maximal moment bound proved by half-threshold
truncation and layer-cake integration in the independent lattice input to `lm:Bus54`. -/
theorem maximal_moment
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (T : Ω ≃ᵐ Ω) (hT : MeasurePreserving T μ μ)
    (h : Ω → ℝ) (hm : Measurable h) (h0 : ∀ ω, 0 ≤ h ω)
    (a : ℝ) (ha : 1 < a) (hi : MemLp h (ENNReal.ofReal a) μ) :
    (∫⁻ ω, forwardMax T h ω ^ a ∂μ) ≤
      ENNReal.ofReal ((2 : ℝ) ^ a * a / (a - 1)) *
        ∫⁻ ω, ENNReal.ofReal (h ω) ^ a ∂μ := by
  have ha0 : 0 < a := lt_trans zero_lt_one ha
  have hint : Integrable h μ :=
    hi.integrable (ENNReal.one_le_ofReal.mpr ha.le)
  -- Finite caps allow the real-valued layer-cake theorem even at infinite maxima.
  let f : ℕ → Ω → ℝ := fun n ω => (min (forwardMax T h ω) (n : ℝ≥0∞)).toReal
  have hfinite (n : ℕ) (ω : Ω) : min (forwardMax T h ω) (n : ℝ≥0∞) ≠ ∞ :=
    ne_top_of_le_ne_top (by simp) (min_le_right _ _)
  have hrepr (n : ℕ) (ω : Ω) : ENNReal.ofReal (f n ω) =
      min (forwardMax T h ω) (n : ℝ≥0∞) := ENNReal.ofReal_toReal (hfinite n ω)
  have hfm (n : ℕ) : Measurable (f n) :=
    ((measurable_forwardMax T T.measurable h hm).min measurable_const).ennreal_toReal
  have hbound (n : ℕ) : (∫⁻ ω, ENNReal.ofReal (f n ω) ^ a ∂μ) ≤
      ENNReal.ofReal ((2 : ℝ) ^ a * a / (a - 1)) *
        ∫⁻ ω, ENNReal.ofReal (h ω) ^ a ∂μ := by
    apply maximal_moment_of_le μ T hT h hm hint h0 a ha (f n) (hfm n)
      (fun _ => ENNReal.toReal_nonneg)
    intro ω
    rw [hrepr]
    exact min_le_left _ _
  -- Monotone convergence removes the caps without a prior finiteness assertion.
  have hmono : Monotone (fun n ω => ENNReal.ofReal (f n ω) ^ a) := by
    intro n m hnm ω
    simp only [hrepr]
    exact ENNReal.rpow_le_rpow (min_le_min_left _ (by exact_mod_cast hnm)) ha0.le
  have hsup (ω : Ω) : (⨆ n, ENNReal.ofReal (f n ω) ^ a) = forwardMax T h ω ^ a := by
    simp only [hrepr]
    change (⨆ n : ℕ, ENNReal.orderIsoRpow a ha0
      (forwardMax T h ω ⊓ (n : ℝ≥0∞))) = _
    rw [← OrderIso.map_iSup, ← inf_iSup_eq, ENNReal.iSup_natCast, inf_top_eq]
    rfl
  simp_rw [← hsup]
  rw [lintegral_iSup (fun n => (hfm n).ennreal_ofReal.pow_const a) hmono]
  exact iSup_le hbound

end ErgodicTheory
end
