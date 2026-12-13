module

public import ErgodicTheory.ContinuousMean
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! Translation and bounded weighting of continuous time means (`aux68`, `aux78`). -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

namespace ErgodicTheory

/-- `aux68`: removing the overlap and translating time leaves the corrected
upper limit R − ℓ; the fixed overlap has vanishing normalized integral. -/
theorem time_mean_of_shift (f : ℝ → ℝ) (hf : Measurable f)
    (hb : ∀ t, |f t| ≤ 1) (ℓ : ℝ) (hℓ : 0 ≤ ℓ) (c : ℝ)
    (hlim : Tendsto (fun R : PositiveRadius => (R : ℝ)⁻¹ *
      ∫ t in Set.Icc 0 (R : ℝ), f (t + ℓ)) radiusAtTop (𝓝 c)) :
    (∀ R : PositiveRadius, IntegrableOn (fun t => f (t + ℓ)) (Set.Icc 0 (R : ℝ))) ∧
    (∀ R : ℝ, 0 < R → IntegrableOn f (Set.Icc 0 R)) ∧
    Tendsto (fun R : ℝ => R⁻¹ * ∫ t in Set.Icc 0 R, f t) atTop (𝓝 c) := by
  have hi (a b : ℝ) : IntegrableOn f (Set.Icc a b) :=
    ⟨hf.aestronglyMeasurable.restrict,
      HasFiniteIntegral.of_bounded (ae_of_all _ hb)⟩
  have hii (a b : ℝ) : IntervalIntegrable f volume a b := by
    exact intervalIntegrable_iff.mpr
      ((hi (min a b) (max a b)).mono_set Set.Ioc_subset_Icc_self)
  let r : ℝ → PositiveRadius := fun R =>
    ⟨max (R - ℓ) 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _)⟩
  have hr : Tendsto r atTop radiusAtTop := by
    apply tendsto_comap_iff.mpr
    apply tendsto_atTop_mono (fun R => le_max_left (R - ℓ) 1)
    exact tendsto_atTop.mpr (fun b =>
      (eventually_ge_atTop (b + ℓ)).mono (fun R hR => by linarith))
  -- The translated average is evaluated at the corrected radius R − ℓ.
  have htail := hlim.comp hr
  have hratio : Tendsto (fun R : ℝ => (R - ℓ) / R) atTop (𝓝 1) := by
    have h : Tendsto (fun R : ℝ => 1 - ℓ * R⁻¹) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ)) (f := atTop)).sub
        (tendsto_const_nhds.mul tendsto_inv_atTop_zero :
          Tendsto (fun R : ℝ => ℓ * R⁻¹) atTop (𝓝 (ℓ * 0)))
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    field_simp
  -- The contribution of the fixed overlap tends to zero after division by R.
  have hhead : Tendsto (fun R : ℝ => R⁻¹ * ∫ t in Set.Icc 0 ℓ, f t)
      atTop (𝓝 0) := by
    simpa using tendsto_inv_atTop_zero.mul_const (∫ t in Set.Icc 0 ℓ, f t)
  refine ⟨fun R => ⟨((hf.comp (measurable_id.add_const ℓ)).aestronglyMeasurable).restrict,
    HasFiniteIntegral.of_bounded (ae_of_all _ fun t => hb (t + ℓ))⟩, fun R _ => hi 0 R, ?_⟩
  have h := hhead.add (hratio.mul htail)
  simp only [zero_add, one_mul] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (ℓ + 1)] with R hR
  have hRpos : 0 < R := by linarith
  have hRℓ : 0 < R - ℓ := by linarith
  have he : (∫ t in Set.Icc 0 R, f t) =
      (∫ t in Set.Icc 0 ℓ, f t) +
      ∫ t in Set.Icc 0 (R - ℓ), f (t + ℓ) := by
    simp only [integral_Icc_eq_integral_Ioc]
    rw [← intervalIntegral.integral_of_le hRpos.le,
      ← intervalIntegral.integral_of_le hℓ,
      ← intervalIntegral.integral_of_le hRℓ.le,
      intervalIntegral.integral_comp_add_right]
    simpa only [zero_add, sub_add_cancel] using
      (intervalIntegral.integral_add_adjacent_intervals (hii 0 ℓ) (hii ℓ R)).symm
  dsimp only [Function.comp_def, r]
  rw [max_eq_left (by linarith : 1 ≤ R - ℓ), he]
  field_simp

/-- `aux78`: a bounded earlier observation does not change convergence to zero
in L², even when it depends on the same sample as the restart state. -/
theorem weighted_L2_error_tendsto
    {Z X ι : Type*} [MeasurableSpace Z] [MeasurableSpace X]
    (μ : Measure Z) [IsProbabilityMeasure μ] (ν : Measure X)
    (x : Z → X) (hx : MeasurePreserving x μ ν)
    (Y : Z → ℝ) (hY : AEStronglyMeasurable Y μ)
    (hYbound : ∀ᵐ z ∂μ, |Y z| ≤ 1)
    (F : ι → X → ℝ) (hF : ∀ i, Integrable (F i) ν)
    (l : Filter ι) (hlim : Tendsto (fun i => eLpNorm (F i) 2 ν) l (𝓝 0)) :
    (∀ i, Integrable (fun z => Y z * F i (x z)) μ) ∧
    Tendsto (fun i => ∫ z, Y z * F i (x z) ∂μ) l (𝓝 0) := by
  have hbound : ∀ᵐ z ∂μ, ‖Y z‖ ≤ 1 := hYbound
  refine ⟨fun i => (hx.integrable_comp_of_integrable (hF i)).bdd_mul hY hbound, ?_⟩
  -- The weighted L¹ error is bounded by the unweighted L² error.
  have hest (i : ι) : ‖∫ z, Y z * F i (x z) ∂μ‖ₑ ≤ eLpNorm (F i) 2 ν := by
    calc
      ‖∫ z, Y z * F i (x z) ∂μ‖ₑ ≤
          ∫⁻ z, ‖Y z * F i (x z)‖ₑ ∂μ := enorm_integral_le_lintegral_enorm _
      _ ≤ ∫⁻ z, ‖F i (x z)‖ₑ ∂μ := by
        apply lintegral_mono_ae
        filter_upwards [hYbound] with z hz
        rw [enorm_mul]
        have hy : ‖Y z‖ₑ ≤ 1 := by
          rw [Real.enorm_eq_ofReal_abs]
          exact (ENNReal.ofReal_le_ofReal hz).trans_eq ENNReal.ofReal_one
        calc
          ‖Y z‖ₑ * ‖F i (x z)‖ₑ ≤ 1 * ‖F i (x z)‖ₑ := by gcongr
          _ = ‖F i (x z)‖ₑ := one_mul _
      _ ≤ eLpNorm (F i ∘ x) 1 μ := lintegral_enorm_le_eLpNorm_one
      _ ≤ eLpNorm (F i ∘ x) 2 μ := eLpNorm_le_eLpNorm_of_exponent_le (by norm_num)
      _ = eLpNorm (F i) 2 ν := eLpNorm_comp_measurePreserving (hF i).1 hx
  -- Squeeze the expectation error and return from the extended norm to ℝ.
  have hzero := tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds hlim (fun i => bot_le) hest
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa only [Function.comp_def, ENNReal.toReal_zero, toReal_enorm] using
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hzero

/-- `aux68` and `aux78`: bounded Fubini and the weighted L² estimate pass a
kernel time mean through an earlier observation, with all integrability guards. -/
theorem weighted_time_mean
    {Z X : Type*} [MeasurableSpace Z] [MeasurableSpace X]
    (μ : Measure Z) [IsProbabilityMeasure μ] (ν : Measure X) [IsProbabilityMeasure ν]
    (x : Z → X) (hx : MeasurePreserving x μ ν)
    (Y : Z → ℝ) (hY : Measurable Y) (hbY : ∀ z, |Y z| ≤ 1)
    (F : ℝ → X → ℝ) (hF : Measurable (Function.uncurry F))
    (hbF : ∀ t x, |F t x| ≤ 1) (c : ℝ)
    (hlim : Tendsto (fun R : PositiveRadius => eLpNorm
      (fun x => (R : ℝ)⁻¹ * (∫ t in Set.Icc 0 (R : ℝ), F t x) - c) 2 ν)
      radiusAtTop (𝓝 0)) :
    (∀ R : PositiveRadius, ∀ x, IntegrableOn (fun t => F t x) (Set.Icc 0 (R : ℝ))) ∧
    (∀ R : PositiveRadius, Integrable
      (fun x => (R : ℝ)⁻¹ * (∫ t in Set.Icc 0 (R : ℝ), F t x) - c) ν) ∧
    Integrable Y μ ∧
    (∀ t, Integrable (fun z => Y z * F t (x z)) μ) ∧
    (∀ R : PositiveRadius, IntegrableOn (fun t => ∫ z, Y z * F t (x z) ∂μ)
      (Set.Icc 0 (R : ℝ))) ∧
    Tendsto (fun R : PositiveRadius => (R : ℝ)⁻¹ *
      ∫ t in Set.Icc 0 (R : ℝ), ∫ z, Y z * F t (x z) ∂μ)
      radiusAtTop (𝓝 (c * ∫ z, Y z ∂μ)) := by
  -- Boundedness gives the product integrals needed for Fubini.
  have hfi (R : PositiveRadius) : Integrable
      (fun q : ℝ × X => F q.1 q.2) ((volume.restrict (Set.Icc 0 (R : ℝ))).prod ν) :=
    ⟨hF.aestronglyMeasurable, HasFiniteIntegral.of_bounded
      (ae_of_all _ fun q => hbF q.1 q.2)⟩
  have hyi : Integrable Y μ :=
    ⟨hY.aestronglyMeasurable, HasFiniteIntegral.of_bounded (ae_of_all _ hbY)⟩
  have hgi (R : PositiveRadius) : Integrable
      (fun q : ℝ × Z => Y q.2 * F q.1 (x q.2))
      ((volume.restrict (Set.Icc 0 (R : ℝ))).prod μ) := by
    refine ⟨((hY.comp measurable_snd).mul
      (hF.comp (measurable_fst.prodMk (hx.measurable.comp measurable_snd)))).aestronglyMeasurable,
      HasFiniteIntegral.of_bounded (C := 1) (ae_of_all _ fun q => ?_)⟩
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul (hbY q.2) (hbF q.1 (x q.2)) (abs_nonneg _) zero_le_one).trans_eq
      (one_mul 1)
  have hAi (R : PositiveRadius) : Integrable
      (fun x => (R : ℝ)⁻¹ * (∫ t in Set.Icc 0 (R : ℝ), F t x) - c) ν :=
    ((hfi R).integral_prod_right.const_mul _).sub (integrable_const c)
  -- The earlier multiplier preserves convergence of the L² error to zero.
  obtain ⟨_, hw⟩ := weighted_L2_error_tendsto μ ν x hx Y hY.aestronglyMeasurable
    (ae_of_all _ hbY) _ hAi radiusAtTop hlim
  have he (R : PositiveRadius) :
      (∫ z, Y z * ((R : ℝ)⁻¹ * (∫ t in Set.Icc 0 (R : ℝ), F t (x z)) - c) ∂μ) =
        (R : ℝ)⁻¹ * (∫ t in Set.Icc 0 (R : ℝ), ∫ z, Y z * F t (x z) ∂μ) -
          c * ∫ z, Y z ∂μ := by
    have hpoint : (fun z => Y z * ((R : ℝ)⁻¹ *
        (∫ t in Set.Icc 0 (R : ℝ), F t (x z)) - c)) =
        (fun z => (R : ℝ)⁻¹ *
          (∫ t in Set.Icc 0 (R : ℝ), Y z * F t (x z)) - c * Y z) := by
      funext z
      rw [integral_const_mul]
      ring
    rw [hpoint, integral_sub ((hgi R).integral_prod_right.const_mul _) (hyi.const_mul _),
      integral_const_mul, integral_const_mul,
      ← integral_integral_swap (hgi R)]
  have hsections (t : ℝ) : Integrable (fun z => Y z * F t (x z)) μ :=
    ⟨((hY.mul ((hF.comp (measurable_const.prodMk hx.measurable))))).aestronglyMeasurable,
      HasFiniteIntegral.of_bounded (C := 1) (ae_of_all _ fun z => by
        rw [Real.norm_eq_abs, abs_mul]
        exact (mul_le_mul (hbY z) (hbF t (x z)) (abs_nonneg _) zero_le_one).trans_eq
          (one_mul 1))⟩
  refine ⟨fun R x => ⟨((hF.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable).restrict,
    HasFiniteIntegral.of_bounded (ae_of_all _ fun t => hbF t x)⟩,
    hAi, hyi, hsections, fun R => (hgi R).integral_prod_left, ?_⟩
  have h := hw.add_const (c * ∫ z, Y z ∂μ)
  simp only [zero_add] at h
  exact h.congr (fun R => by rw [he]; exact sub_add_cancel _ _)

end ErgodicTheory
