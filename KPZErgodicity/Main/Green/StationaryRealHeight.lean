module

public import KPZErgodicity.Main.Green.StationaryHeightL1
public import KPZErgodicity.Main.Green.StationaryTimeOrigin

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace KPZErgodicity

/-- The power estimates of `stationary_brownian_start_power_window_bound` give a
uniform absolute first moment for the zero-slope height over the unit window. -/
theorem stationary_brownian_start_unit_window_abs_bound
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (V : BrownianStartSample Ω → BrownianStartSolution) (hVm : Measurable V)
    (hV : ∀ᵐ p ∂P.prod BM, is_brownian_start_solution (Z p.1) p.2 0 0 (V p)) :
    ∃ K : ℝ, ∀ (t : Set.Ici (0 : ℝ)), (t : ℝ) ≤ 1 →
      Integrable (fun p => |Real.log (brownianStartValue 0 (V p) t t.2 0)|) (P.prod BM) ∧
      (∫ p, |Real.log (brownianStartValue 0 (V p) t t.2 0)| ∂P.prod BM) ≤ K := by
  obtain ⟨Kp, _, hp⟩ := stationary_brownian_start_power_window_bound 2 1 (Or.inr (by norm_num))
  obtain ⟨Kn, _, hn⟩ := stationary_brownian_start_power_window_bound (-2) 1 (Or.inl (by norm_num))
  refine ⟨1 + Kp + Kn, ?_⟩
  intro t ht
  have hip := hp Ω P W hW Z hZ BM hBM V hVm hV t ht 0
  have hin := hn Ω P W hW Z hZ BM hBM V hVm hV t ht 0
  have hi := (stationary_brownian_start_height_integrable P W hW Z hZ BM hBM V hVm hV t 0).1.abs
  refine ⟨hi, ?_⟩
  -- The positive and inverse moments dominate the square of the logarithm.
  have hpoint (p : BrownianStartSample Ω) :
      |Real.log (brownianStartValue 0 (V p) t t.2 0)| ≤
        1 + brownianStartValue 0 (V p) t t.2 0 ^ (2 : ℝ) +
          brownianStartValue 0 (V p) t t.2 0 ^ (-2 : ℝ) := by
    have hz : 0 < brownianStartValue 0 (V p) t t.2 0 := (V p).2 _
    have hs := KPZInvariance.abs_log_rpow_le_rpow_add_rpow_neg hz (by norm_num : (0 : ℝ) ≤ 2)
    rw [Real.rpow_two, sq_abs] at hs
    nlinarith [sq_abs (Real.log (brownianStartValue 0 (V p) t t.2 0)), sq_nonneg (|Real.log (brownianStartValue 0 (V p) t t.2 0)| - 1)]
  have hb := integral_mono hi ((integrable_const 1).add hip.1 |>.add hin.1) hpoint
  have hadd : (∫ p, 1 + brownianStartValue 0 (V p) t t.2 0 ^ (2 : ℝ) +
      brownianStartValue 0 (V p) t t.2 0 ^ (-2 : ℝ) ∂P.prod BM) =
      (∫ _p : BrownianStartSample Ω, (1 : ℝ) ∂P.prod BM) +
      (∫ p, brownianStartValue 0 (V p) t t.2 0 ^ (2 : ℝ) ∂P.prod BM) +
      (∫ p, brownianStartValue 0 (V p) t t.2 0 ^ (-2 : ℝ) ∂P.prod BM) := by
    simpa only [Pi.add_apply] using (integral_add ((integrable_const 1).add hip.1) hin.1).trans (congrArg (fun x : ℝ => x + ∫ p, brownianStartValue 0 (V p) t t.2 0 ^ (-2 : ℝ) ∂P.prod BM) (integral_add (integrable_const 1) hip.1))
  simp only [Pi.add_apply] at hb
  rw [hadd] at hb
  simp only [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul,
    mul_one, abs_zero, mul_zero, zero_div, Real.exp_zero, mul_one] at hb hip hin
  linarith [hip.2, hin.2]

/-- The increment law `stationary_brownian_start_height_increment_law` and the
unit-window moment estimate bound all fractional increments uniformly in their start. -/
theorem stationary_brownian_start_unit_increment_abs_bound
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (V : BrownianStartSample Ω → BrownianStartSolution) (hVm : Measurable V)
    (hV : ∀ᵐ p ∂P.prod BM, is_brownian_start_solution (Z p.1) p.2 0 0 (V p)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (t : Set.Ici (0 : ℝ)) (r : ℝ) (hr : 0 ≤ r), r ≤ 1 →
      Integrable (fun p => |Real.log (brownianStartValue 0 (V p) (t + r)
        (add_nonneg t.2 hr) 0) - Real.log (brownianStartValue 0 (V p) t t.2 0)|) (P.prod BM) ∧
      (∫ p, |Real.log (brownianStartValue 0 (V p) (t + r) (add_nonneg t.2 hr) 0) -
        Real.log (brownianStartValue 0 (V p) t t.2 0)| ∂P.prod BM) ≤ K := by
  obtain ⟨K, hK⟩ := stationary_brownian_start_unit_window_abs_bound P W hW Z hZ BM hBM V hVm hV
  have hK0 : 0 ≤ K := (integral_nonneg (fun _ => abs_nonneg _)).trans (hK ⟨0, le_rfl⟩ (by norm_num)).2
  refine ⟨K, hK0, ?_⟩
  intro t r hr hr1
  rcases hr.eq_or_lt with rfl | hrpos
  · -- A zero remainder is the literal zero increment.
    simpa only [add_zero, sub_self, abs_zero, integral_zero] using
      (show Integrable (fun _ : BrownianStartSample Ω => (0 : ℝ)) (P.prod BM) ∧ 0 ≤ K from
        ⟨integrable_zero _ _ _, hK0⟩)
  · -- Transfer the absolute value through the increment law, without independence.
    have hlaw := (stationary_brownian_start_height_increment_law P W hW Z hZ BM hBM V hV
      t r hrpos).comp measurable_abs
    exact ⟨hlaw.integrable_iff.mpr (hK ⟨r, hr⟩ hr1).1,
      hlaw.integral_eq.trans_le (hK ⟨r, hr⟩ hr1).2⟩

/-- The bound `stationary_brownian_start_spatial_abs_bound` vanishes after
normalization by any diverging positive real durations in a linear window. -/
theorem stationary_brownian_start_spatial_real_normalized_tendsto
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω) (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (V : BrownianStartSample Ω → BrownianStartSolution)
    (hV : ∀ᵐ p ∂P.prod BM, is_brownian_start_solution (Z p.1) p.2 0 0 (V p))
    (d x : ℕ → ℝ) (hd : ∀ n, 0 < d n) (hlim : Tendsto d atTop atTop)
    (C : ℝ) (hC : 0 ≤ C) (hx : ∀ᶠ n in atTop, |x n| ≤ C * d n) :
    Tendsto (fun n : ℕ =>
      (∫ p, |Real.log (brownianStartValue 0 (V p) (d n) (hd n).le (x n)) -
        Real.log (brownianStartValue 0 (V p) (d n) (hd n).le 0)| ∂P.prod BM) / d n)
      atTop (𝓝 0) := by
  -- The square-root window grows more slowly than the duration.
  have hbound : Tendsto (fun n : ℕ => Real.sqrt C / Real.sqrt (d n)) atTop (𝓝 0) := by
    have h := (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hlim)).const_mul
      (Real.sqrt C)
    simpa only [div_eq_mul_inv, Function.comp_apply, mul_zero] using h
  apply squeeze_zero' ?_ ?_ hbound
  · exact Eventually.of_forall fun n => div_nonneg (integral_nonneg fun _ => abs_nonneg _) (hd n).le
  · filter_upwards [hx] with n hn
    have hb := (stationary_brownian_start_spatial_abs_bound P W hW Z hZ BM hBM V hV
      ⟨d n, (hd n).le⟩ (x n)).2.2
    calc
      _ ≤ Real.sqrt |x n| / d n := div_le_div_of_nonneg_right hb (hd n).le
      _ ≤ Real.sqrt (C * d n) / d n :=
        div_le_div_of_nonneg_right (Real.sqrt_le_sqrt hn) (hd n).le
      _ = Real.sqrt C / Real.sqrt (d n) := by
        rw [Real.sqrt_mul hC]
        field_simp [ne_of_gt (hd n), ne_of_gt (Real.sqrt_pos.2 (hd n))]
        rw [Real.sq_sqrt (hd n).le]

/-- Fractional increments are negligible on the duration scale, by
`stationary_brownian_start_height_increment_law` and the unit-window moment bound. -/
theorem stationary_brownian_start_fractional_increment_L1
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω) (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (V : BrownianStartSample Ω → BrownianStartSolution) (hVm : Measurable V)
    (hV : ∀ᵐ p ∂P.prod BM, is_brownian_start_solution (Z p.1) p.2 0 0 (V p))
    (d : ℕ → ℝ) (hd : ∀ n, 0 < d n) (hlim : Tendsto d atTop atTop) :
    (∀ n, Integrable (fun p => |Real.log (brownianStartValue 0 (V p) (d n) (hd n).le 0) -
      Real.log (brownianStartValue 0 (V p) (⌊d n⌋₊ : ℝ) (Nat.cast_nonneg _) 0)|) (P.prod BM)) ∧
    Tendsto (fun n => (∫ p, |Real.log (brownianStartValue 0 (V p) (d n) (hd n).le 0) -
      Real.log (brownianStartValue 0 (V p) (⌊d n⌋₊ : ℝ) (Nat.cast_nonneg _) 0)| ∂P.prod BM) /
      d n) atTop (𝓝 0) := by
  obtain ⟨K, _, hK⟩ := stationary_brownian_start_unit_increment_abs_bound P W hW Z hZ BM hBM V hVm hV
  have hb (n : ℕ) : Integrable (fun p => |Real.log (brownianStartValue 0 (V p) (d n) (hd n).le 0) -
      Real.log (brownianStartValue 0 (V p) (⌊d n⌋₊ : ℝ) (Nat.cast_nonneg _) 0)|) (P.prod BM) ∧
      (∫ p, |Real.log (brownianStartValue 0 (V p) (d n) (hd n).le 0) -
      Real.log (brownianStartValue 0 (V p) (⌊d n⌋₊ : ℝ) (Nat.cast_nonneg _) 0)| ∂P.prod BM) ≤ K := by
    -- The remainder lies in [0,1), including the literal zero case.
    have hr : 0 ≤ d n - (⌊d n⌋₊ : ℝ) := sub_nonneg.mpr (Nat.floor_le (hd n).le)
    have hr1 : d n - (⌊d n⌋₊ : ℝ) ≤ 1 := by linarith [Nat.lt_floor_add_one (d n)]
    have h := hK ⟨(⌊d n⌋₊ : ℝ), Nat.cast_nonneg _⟩ (d n - (⌊d n⌋₊ : ℝ)) hr hr1
    simpa only [add_sub_cancel] using h
  refine ⟨fun n => (hb n).1, ?_⟩
  -- A uniform increment moment divided by a diverging duration tends to zero.
  have hz : Tendsto (fun n => K / d n) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, Function.comp_apply, mul_zero] using
      ((tendsto_inv_atTop_zero.comp hlim).const_mul K)
  apply squeeze_zero' ?_ ?_ hz
  · exact Eventually.of_forall fun n => div_nonneg (integral_nonneg fun _ => abs_nonneg _) (hd n).le
  · exact Eventually.of_forall fun n => div_le_div_of_nonneg_right (hb n).2 (hd n).le

/-- Along the floors of real durations, the integer centered L¹ error in
`stationary_brownian_start_centered_height_L1` remains negligible. -/
theorem stationary_brownian_start_floor_centered_L1
    (ι : HermiteSobolev.Inclusion) (U : HermiteSobolev.L2Actions)
    (R : HermiteSobolev.TestActions ι U) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (V : BrownianStartSample HermiteSobolev.HDual → BrownianStartSolution) (hVm : Measurable V)
    (hV : ∀ᵐ p ∂P.1.prod BM, is_brownian_start_solution (Z p.1) p.2 0 0 (V p))
    (d : ℕ → ℝ) (hd : ∀ n, 0 < d n) (hlim : Tendsto d atTop atTop) :
    let H : ℕ → BrownianStartSample HermiteSobolev.HDual → ℝ := fun k p =>
      Real.log (brownianStartValue 0 (V p) (k : ℝ) (Nat.cast_nonneg k) 0)
    let a := ∫ p, H 1 p - H 0 p ∂P.1.prod BM
    Tendsto (fun n => ∫ p, |(H ⌊d n⌋₊ p - H 0 p) / (d n) -
      a * ((⌊d n⌋₊ : ℝ) / d n)| ∂P.1.prod BM) atTop (𝓝 0) := by
  let : IsProbabilityMeasure P.1 := P.property.1
  let H : ℕ → BrownianStartSample HermiteSobolev.HDual → ℝ := fun k p =>
    Real.log (brownianStartValue 0 (V p) (k : ℝ) (Nat.cast_nonneg k) 0)
  let a := ∫ p, H 1 p - H 0 p ∂P.1.prod BM
  let e : ℕ → ℝ := fun k => ∫ p, |(H k p - H 0 p) / (k : ℝ) - a| ∂P.1.prod BM
  have he : Tendsto e atTop (𝓝 0) := by
    simpa only [e, a, H, Nat.cast_zero, Nat.cast_one] using
    (stationary_brownian_start_centered_height_L1 ι U R P W hW hrecall Z hZ BM hBM V hVm hV).2.2
  have hk : Tendsto (fun n => ⌊d n⌋₊) atTop atTop := tendsto_nat_floor_atTop.comp hlim
  have hr : Tendsto (fun n => (⌊d n⌋₊ : ℝ) / d n) atTop (𝓝 1) :=
    tendsto_nat_floor_div_atTop.comp hlim
  have ht : Tendsto (fun n => e ⌊d n⌋₊ * ((⌊d n⌋₊ : ℝ) / d n)) atTop (𝓝 0) := by
    simpa only [zero_mul, Function.comp_apply] using (he.comp hk).mul hr
  apply ht.congr'
  filter_upwards [hk.eventually (eventually_ge_atTop 1)] with n hn
  have hk0 : (⌊d n⌋₊ : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one hn))
  have hratio : 0 ≤ (⌊d n⌋₊ : ℝ) / d n := div_nonneg (Nat.cast_nonneg _) (hd n).le
  -- Factor the floor-to-duration ratio out of the integer error integral.
  calc
    e ⌊d n⌋₊ * ((⌊d n⌋₊ : ℝ) / d n) =
        ∫ p, |(H ⌊d n⌋₊ p - H 0 p) / (⌊d n⌋₊ : ℝ) - a| *
          ((⌊d n⌋₊ : ℝ) / d n) ∂P.1.prod BM := by
      rw [integral_mul_const]
    _ = ∫ p, |(H ⌊d n⌋₊ p - H 0 p) / d n -
        a * ((⌊d n⌋₊ : ℝ) / d n)| ∂P.1.prod BM := by
      apply integral_congr_ae
      filter_upwards [] with p
      have halg : ((H ⌊d n⌋₊ p - H 0 p) / (⌊d n⌋₊ : ℝ) - a) *
          ((⌊d n⌋₊ : ℝ) / d n) = (H ⌊d n⌋₊ p - H 0 p) / d n -
          a * ((⌊d n⌋₊ : ℝ) / d n) := by
        field_simp [hk0, ne_of_gt (hd n)]
      rw [← halg, abs_mul, abs_of_nonneg hratio]

/-- Real-time zero-slope growth follows from `stationary_brownian_start_centered_height_L1`
and `stationary_brownian_start_height_increment_law`. -/
theorem stationary_brownian_start_real_centered_L1
    (ι : HermiteSobolev.Inclusion) (U : HermiteSobolev.L2Actions)
    (R : HermiteSobolev.TestActions ι U) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (V : BrownianStartSample HermiteSobolev.HDual → BrownianStartSolution) (hVm : Measurable V)
    (hV : ∀ᵐ p ∂P.1.prod BM, is_brownian_start_solution (Z p.1) p.2 0 0 (V p))
    (d : ℕ → ℝ) (hd : ∀ n, 0 < d n) (hlim : Tendsto d atTop atTop) :
    let H : (t : ℝ) → (0 ≤ t) → BrownianStartSample HermiteSobolev.HDual → ℝ := fun t ht p =>
      Real.log (brownianStartValue 0 (V p) t ht 0)
    let a := ∫ p, H 1 (by norm_num) p - H 0 (by norm_num) p ∂P.1.prod BM
    (∀ n, Integrable (fun p => |(H (d n) (hd n).le p - H 0 (by norm_num) p) / d n - a|)
      (P.1.prod BM)) ∧
    Tendsto (fun n => ∫ p, |(H (d n) (hd n).le p - H 0 (by norm_num) p) / d n - a|
      ∂P.1.prod BM) atTop (𝓝 0) := by
  let : IsProbabilityMeasure P.1 := P.property.1
  let μ := P.1.prod BM
  let H : (t : ℝ) → (0 ≤ t) → BrownianStartSample HermiteSobolev.HDual → ℝ := fun t ht p =>
    Real.log (brownianStartValue 0 (V p) t ht 0)
  let a := ∫ p, H 1 (by norm_num) p - H 0 (by norm_num) p ∂μ
  let k : ℕ → ℝ := fun n => (⌊d n⌋₊ : ℝ)
  let A (n : ℕ) (p : BrownianStartSample HermiteSobolev.HDual) :=
    (H (k n) (Nat.cast_nonneg _) p - H 0 (by norm_num) p) / d n - a * (k n / d n)
  let B (n : ℕ) (p : BrownianStartSample HermiteSobolev.HDual) :=
    (H (d n) (hd n).le p - H (k n) (Nat.cast_nonneg _) p) / d n
  let c (n : ℕ) := a * (k n / d n - 1)
  have hH (t : Set.Ici (0 : ℝ)) : Integrable (H t t.2) μ :=
    (stationary_brownian_start_height_integrable P.1 W hW Z hZ BM hBM V hVm hV t 0).1
  have hiA (n : ℕ) : Integrable (fun p => |A n p|) μ :=
    (((hH ⟨k n, Nat.cast_nonneg _⟩).sub (hH ⟨0, by norm_num⟩)).div_const _ |>.sub
      (integrable_const _)).abs
  have hiB (n : ℕ) : Integrable (fun p => |B n p|) μ :=
    (((hH ⟨d n, (hd n).le⟩).sub (hH ⟨k n, Nat.cast_nonneg _⟩)).div_const _).abs
  have hi (n : ℕ) : Integrable (fun p => |(H (d n) (hd n).le p - H 0 (by norm_num) p) /
      d n - a|) μ := (((hH ⟨d n, (hd n).le⟩).sub (hH ⟨0, by norm_num⟩)).div_const _ |>.sub
        (integrable_const _)).abs
  refine ⟨hi, ?_⟩
  -- The floor error, fractional increment, and deterministic floor correction vanish.
  have hA : Tendsto (fun n => ∫ p, |A n p| ∂μ) atTop (𝓝 0) := by
    simpa only [A, H, a, k, μ, Nat.cast_zero, Nat.cast_one] using
      stationary_brownian_start_floor_centered_L1 ι U R P W hW hrecall Z hZ BM hBM V hVm hV d hd hlim
  have hB0 := (stationary_brownian_start_fractional_increment_L1 P.1 W hW Z hZ BM hBM V hVm hV d hd hlim).2
  have hB : Tendsto (fun n => ∫ p, |B n p| ∂μ) atTop (𝓝 0) := by
    apply hB0.congr'
    filter_upwards [] with n
    simp only [B, H, k, μ, abs_div, abs_of_pos (hd n), integral_div]
  have hc : Tendsto (fun n => |c n|) atTop (𝓝 0) := by
    have hr : Tendsto (fun n => k n / d n) atTop (𝓝 1) := tendsto_nat_floor_div_atTop.comp hlim
    simpa only [c, sub_self, mul_zero, abs_zero] using (((tendsto_const_nhds : Tendsto (fun _ : ℕ => a) atTop (𝓝 a)).mul
      (hr.sub (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)))).abs)
  have hsum : Tendsto (fun n => (∫ p, |A n p| ∂μ) + (∫ p, |B n p| ∂μ) + |c n|)
      atTop (𝓝 0) := by simpa only [zero_add] using (hA.add hB).add hc
  apply squeeze_zero' ?_ ?_ hsum
  · exact Eventually.of_forall fun _ => integral_nonneg fun _ => abs_nonneg _
  · filter_upwards [] with n
    have hpoint (p : BrownianStartSample HermiteSobolev.HDual) :
        |(H (d n) (hd n).le p - H 0 (by norm_num) p) / d n - a| ≤
          |A n p| + |B n p| + |c n| := by
      have heq : (H (d n) (hd n).le p - H 0 (by norm_num) p) / d n - a =
          A n p + B n p + c n := by dsimp [A, B, c]; ring
      rw [heq]
      exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    have hb := integral_mono (hi n) ((hiA n).add (hiB n) |>.add (integrable_const _)) hpoint
    have hs := integral_add ((hiA n).add (hiB n)) (integrable_const |c n|)
    have hs2 := integral_add (hiA n) (hiB n)
    simp only [Pi.add_apply, integral_const, probReal_univ, one_smul] at hs hs2
    rw [hs2] at hs
    simpa only [Pi.add_apply, hs] using hb

/-- The real-duration zero-slope centered limit extends to linear spatial windows by
`stationary_brownian_start_spatial_abs_bound` and `stationary_brownian_start_real_centered_L1`. -/
theorem stationary_brownian_start_moving_real_centered_L1
    (ι : HermiteSobolev.Inclusion) (U : HermiteSobolev.L2Actions)
    (R : HermiteSobolev.TestActions ι U) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (V : BrownianStartSample HermiteSobolev.HDual → BrownianStartSolution) (hVm : Measurable V)
    (hV : ∀ᵐ p ∂P.1.prod BM, is_brownian_start_solution (Z p.1) p.2 0 0 (V p))
    (d x : ℕ → ℝ) (hd : ∀ n, 0 < d n) (hlim : Tendsto d atTop atTop)
    (C : ℝ) (hC : 0 ≤ C) (hx : ∀ᶠ n in atTop, |x n| ≤ C * d n) :
    let a := ∫ p, Real.log (brownianStartValue 0 (V p) 1 (by norm_num) 0) -
      Real.log (brownianStartValue 0 (V p) 0 (by norm_num) 0) ∂P.1.prod BM
    (∀ n, Integrable (fun p => |Real.log (brownianStartValue 0 (V p) (d n) (hd n).le (x n)) /
      d n - a|) (P.1.prod BM)) ∧
    Tendsto (fun n => ∫ p, |Real.log (brownianStartValue 0 (V p) (d n) (hd n).le (x n)) /
      d n - a| ∂P.1.prod BM) atTop (𝓝 0) := by
  let : IsProbabilityMeasure P.1 := P.property.1
  let μ := P.1.prod BM
  let a := ∫ p, Real.log (brownianStartValue 0 (V p) 1 (by norm_num) 0) -
    Real.log (brownianStartValue 0 (V p) 0 (by norm_num) 0) ∂μ
  let H (n : ℕ) (y : ℝ) (p : BrownianStartSample HermiteSobolev.HDual) :=
    Real.log (brownianStartValue 0 (V p) (d n) (hd n).le y)
  let E (n : ℕ) (p : BrownianStartSample HermiteSobolev.HDual) := H n 0 p / d n - a
  let D (n : ℕ) (p : BrownianStartSample HermiteSobolev.HDual) := (H n (x n) p - H n 0 p) / d n
  have hH (n : ℕ) (y : ℝ) : Integrable (H n y) μ :=
    (stationary_brownian_start_height_integrable P.1 W hW Z hZ BM hBM V hVm hV
      ⟨d n, (hd n).le⟩ y).1
  have hi (n : ℕ) : Integrable (fun p => |H n (x n) p / d n - a|) μ :=
    (((hH n (x n)).div_const _).sub (integrable_const _)).abs
  have hiE (n : ℕ) : Integrable (fun p => |E n p|) μ :=
    (((hH n 0).div_const _).sub (integrable_const _)).abs
  have hiD (n : ℕ) : Integrable (fun p => |D n p|) μ :=
    (((hH n (x n)).sub (hH n 0)).div_const _).abs
  refine ⟨hi, ?_⟩
  -- Brownian initial data pins the height at time zero and the origin.
  have hpin := (PathLaws.is_two_sided_brownian_with_drift_aemeasurable_zero_provider
    BM (fun B => B) 1 0 hBM).2
  have hzero : ∀ᵐ p ∂μ, Real.log (brownianStartValue 0 (V p) 0 (by norm_num) 0) = 0 := by
    filter_upwards [hV, (Measure.quasiMeasurePreserving_snd (μ := P.1) (ν := BM)).ae hpin] with p hp hB
    rw [brownian_start_initial_height (Z p.1) p.2 0 0 (V p) hp 0, hB, mul_zero, add_zero]
  have hreal := (stationary_brownian_start_real_centered_L1 ι U R P W hW hrecall Z hZ BM hBM V hVm hV d hd hlim).2
  have hE : Tendsto (fun n => ∫ p, |E n p| ∂μ) atTop (𝓝 0) := by
    apply hreal.congr'
    filter_upwards [] with n
    apply integral_congr_ae
    filter_upwards [hzero] with p hp
    simp only [E, H, a, μ, hp, sub_zero]
  have hsp := stationary_brownian_start_spatial_real_normalized_tendsto P.1 W hW Z hZ BM hBM V hV d x hd hlim C hC hx
  have hD : Tendsto (fun n => ∫ p, |D n p| ∂μ) atTop (𝓝 0) := by
    apply hsp.congr'
    filter_upwards [] with n
    simp only [D, H, μ, abs_div, abs_of_pos (hd n), integral_div]
  have hsum : Tendsto (fun n => (∫ p, |E n p| ∂μ) + ∫ p, |D n p| ∂μ) atTop (𝓝 0) := by
    simpa only [zero_add] using hE.add hD
  -- The moving endpoint differs from the origin by the pinned spatial increment.
  apply squeeze_zero' ?_ ?_ hsum
  · exact Eventually.of_forall fun _ => integral_nonneg fun _ => abs_nonneg _
  · filter_upwards [] with n
    have hpoint (p : BrownianStartSample HermiteSobolev.HDual) :
        |H n (x n) p / d n - a| ≤ |E n p| + |D n p| := by
      have heq : H n (x n) p / d n - a = E n p + D n p := by dsimp [E, D]; ring
      rw [heq]
      exact abs_add_le _ _
    have hb := integral_mono (hi n) ((hiE n).add (hiD n)) hpoint
    have hs := integral_add (hiE n) (hiD n)
    simp only [Pi.add_apply] at hb hs
    rw [hs] at hb
    exact hb

/-- Tilted Brownian-start height has the real-duration L¹ limit obtained from
`brownian_start_height_time_origin_tilt_law` and
`stationary_brownian_start_moving_real_centered_L1`. -/
theorem stationary_brownian_start_drift_real_height_L1
    (ι : HermiteSobolev.Inclusion) (U : HermiteSobolev.L2Actions)
    (R : HermiteSobolev.TestActions ι U) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (V : BrownianStartSample HermiteSobolev.HDual → BrownianStartSolution) (hVm : Measurable V)
    (hV : ∀ᵐ p ∂P.1.prod BM, is_brownian_start_solution (Z p.1) p.2 0 0 (V p))
    (lam : ℝ) (s x d : ℕ → ℝ) (hd : ∀ n, 0 < d n) (hlim : Tendsto d atTop atTop)
    (VS V0 : ℕ → BrownianStartSample HermiteSobolev.HDual → BrownianStartSolution)
    (hVS : ∀ n, ∀ᵐ p ∂P.1.prod BM, is_brownian_start_solution (Z p.1) p.2 lam (s n) (VS n p))
    (hV0 : ∀ n, ∀ᵐ p ∂P.1.prod BM, is_brownian_start_solution (Z p.1) p.2 lam 0 (V0 n p))
    (C : ℝ) (hC : 0 ≤ C) (hx : ∀ᶠ n in atTop, |x n| ≤ C * d n) :
    let H : ℕ → BrownianStartSample HermiteSobolev.HDual → ℝ := fun n p =>
      Real.log (brownianStartValue (s n) (VS n p) (s n + d n) (le_add_of_nonneg_right (hd n).le) (x n))
    let a := ∫ p, Real.log (brownianStartValue 0 (V p) 1 (by norm_num) 0) -
      Real.log (brownianStartValue 0 (V p) 0 (by norm_num) 0) ∂P.1.prod BM
    (∀ n, Integrable (H n) (P.1.prod BM)) ∧
    (∀ n, Integrable (fun p => |H n p / d n - (a + lam * x n / d n + lam ^ 2 / 2)|)
      (P.1.prod BM)) ∧
    Tendsto (fun n => ∫ p, |H n p / d n - (a + lam * x n / d n + lam ^ 2 / 2)|
      ∂P.1.prod BM) atTop (𝓝 0) := by
  let : IsProbabilityMeasure P.1 := P.property.1
  let μ := P.1.prod BM
  let a := ∫ p, Real.log (brownianStartValue 0 (V p) 1 (by norm_num) 0) -
    Real.log (brownianStartValue 0 (V p) 0 (by norm_num) 0) ∂μ
  let H (n : ℕ) (p : BrownianStartSample HermiteSobolev.HDual) :=
    Real.log (brownianStartValue (s n) (VS n p) (s n + d n) (le_add_of_nonneg_right (hd n).le) (x n))
  let y (n : ℕ) := x n + lam * d n
  let G (n : ℕ) (p : BrownianStartSample HermiteSobolev.HDual) :=
    Real.log (brownianStartValue 0 (V p) (d n) (hd n).le (y n))
  -- The shear preserves the linear spatial window for either sign of the tilt.
  have hy : ∀ᶠ n in atTop, |y n| ≤ (C + |lam|) * d n := by
    filter_upwards [hx] with n hn
    calc
      |y n| ≤ |x n| + |lam * d n| := abs_add_le _ _
      _ ≤ C * d n + |lam| * d n := by
        rw [abs_mul, abs_of_pos (hd n)]
        exact add_le_add hn le_rfl
      _ = (C + |lam|) * d n := by ring
  have hg := stationary_brownian_start_moving_real_centered_L1 ι U R P W hW hrecall Z hZ BM hBM
    V hVm hV d y hd hlim (C + |lam|) (add_nonneg hC (abs_nonneg _)) hy
  have hlaw (n : ℕ) : IdentDistrib (H n)
      (fun p => G n p + lam * x n + lam ^ 2 * d n / 2) μ μ :=
    brownian_start_height_time_origin_tilt_law ι U R P W hW hrecall Z hZ BM hBM
      (s n) (d n) (hd n) lam (x n) (VS n) (V0 n) V (hVS n) (hV0 n) hV
  have hHi (n : ℕ) : Integrable (H n) μ := by
    apply (hlaw n).integrable_iff.mpr
    exact (((stationary_brownian_start_height_integrable P.1 W hW Z hZ BM hBM V hVm hV
      ⟨d n, (hd n).le⟩ (y n)).1.add (integrable_const _)).add (integrable_const _))
  have herr (n : ℕ) : IdentDistrib
      (fun p => |H n p / d n - (a + lam * x n / d n + lam ^ 2 / 2)|)
      (fun p => |G n p / d n - a|) μ μ := by
    -- Transfer the whole absolute error; the deterministic tilt cancels exactly.
    have hm : Measurable (fun z : ℝ => |z / d n - (a + lam * x n / d n + lam ^ 2 / 2)|) :=
      ((measurable_id.div_const _).sub_const _).abs
    have h := (hlaw n).comp hm
    have heq (p : BrownianStartSample HermiteSobolev.HDual) :
        |(G n p + lam * x n + lam ^ 2 * d n / 2) / d n -
          (a + lam * x n / d n + lam ^ 2 / 2)| = |G n p / d n - a| := by
      congr 1
      field_simp [ne_of_gt (hd n)]
      ring
    change IdentDistrib (fun p => |H n p / d n - (a + lam * x n / d n + lam ^ 2 / 2)|)
      (fun p => |(G n p + lam * x n + lam ^ 2 * d n / 2) / d n -
        (a + lam * x n / d n + lam ^ 2 / 2)|) μ μ at h
    simpa only [heq] using h
  refine ⟨hHi, fun n => (herr n).integrable_iff.mpr (hg.1 n), ?_⟩
  -- The law is valid for each deterministic start, so no restriction on s is needed.
  apply hg.2.congr'
  filter_upwards [] with n
  exact (herr n).integral_eq.symm

end KPZErgodicity
