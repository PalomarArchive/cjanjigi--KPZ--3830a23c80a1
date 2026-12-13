module

public import KPZErgodicity.Main.Green.StationaryMeanMoments
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

/-! # The full-line heat integral in the Green rate identification

Source labels: `women`, `f-la` at tilt zero, and the expanding boxes of
`thm:Z-cont` (`Z-cont`). The centering rate remains an arbitrary real parameter.
-/

open MeasureTheory Filter Set
open scoped Topology

namespace KPZErgodicity

private theorem green_rate_box_full_line
    (R : ℕ → ℝ → ℝ) (a₀ : ℝ)
    (hshape : ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ (n : ℕ) (x : ℝ), (n : ℝ) + 1 ≤ (N : ℝ) → |x| ≤ (N : ℝ) →
        |Real.log (R n x) - a₀ * ((n : ℝ) + 1)| ≤ ε * (N : ℝ))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ x : ℝ,
      |Real.log (R n x) - a₀ * ((n : ℝ) + 1)| ≤
        ε * (((n : ℝ) + 1) + |x| + 1) := by
  obtain ⟨N₀, hN₀⟩ := hshape ε hε
  filter_upwards [eventually_ge_atTop N₀] with n hn
  intro x
  -- Enlarge the box separately at each spatial point, keeping its threshold fixed.
  let N := max (n + 1) ⌈|x|⌉₊
  have hnN : n + 1 ≤ N := le_max_left _ _
  have hxN : ⌈|x|⌉₊ ≤ N := le_max_right _ _
  have hdN : (n : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hnN
  have habsN : |x| ≤ (N : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hxN)
  have hN : (N : ℝ) ≤ ((n : ℝ) + 1) + |x| + 1 := by
    dsimp [N]
    rw [Nat.cast_max, Nat.cast_add, Nat.cast_one]
    apply max_le
    · linarith only [abs_nonneg x]
    · have hc := Nat.ceil_lt_add_one (abs_nonneg x)
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith only [hc, hn0]
  exact (hN₀ N (hn.trans ((Nat.le_succ n).trans hnN)) n x hdN habsN).trans
    (mul_le_mul_of_nonneg_left hN hε.le)

private theorem green_rate_heat_envelope (d ε : ℝ) (hd : 0 < d) (hε : 0 ≤ ε) :
    Integrable (fun x : ℝ => GreensCDRP.heat d (0 - x) * Real.exp (2 * ε * |x|)) ∧
      (∫ x : ℝ, GreensCDRP.heat d (0 - x) * Real.exp (2 * ε * |x|)) ≤
        2 * Real.exp (2 * ε ^ 2 * d) := by
  -- The whole-line upper weight is a Gaussian exponential moment.
  obtain ⟨hgi, hgb⟩ := StationaryMean.gaussian_integral_exp_abs_le
    0 (NNReal.mk d hd.le) d (2 * ε) le_rfl (by positivity)
  refine ⟨(StationaryMean.integrable_gaussian_iff_heat d hd 0 _).mp hgi, ?_⟩
  rw [StationaryMean.integral_gaussian_eq_heat d hd 0 _ hgi] at hgb
  simpa only [abs_zero, mul_zero, Real.exp_zero, mul_one,
    show d * (2 * ε) ^ 2 / 2 = 2 * ε ^ 2 * d by ring] using hgb

private theorem green_rate_heat_on_unit_interval (d x : ℝ) (hd : 1 ≤ d)
    (hx : x ∈ Icc (-1 : ℝ) 1) :
    Real.exp (-(1 / 2 : ℝ)) / Real.sqrt (2 * Real.pi * d) ≤
      GreensCDRP.heat d (0 - x) := by
  have hd0 : 0 < d := lt_of_lt_of_le zero_lt_one hd
  -- On the fixed interval the Gaussian exponential is bounded below uniformly.
  have hx2 : (0 - x) ^ 2 ≤ 1 := by
    have habs : |x| ≤ 1 := abs_le.mpr hx
    nlinarith only [sq_abs x, sq_nonneg (1 - |x|), habs, abs_nonneg x]
  have hexp : -(1 / 2 : ℝ) ≤ -((0 - x) ^ 2) / (2 * d) := by
    apply (le_div_iff₀ (by positivity : 0 < 2 * d)).mpr
    linarith only [hx2, hd]
  rw [GreensCDRP.HeatKernel.heat_eq_of_pos hd0, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (by positivity)

private theorem green_rate_integral_bounds
    (R : ℝ → ℝ) (hR : Measurable R) (hpos : ∀ x, 0 < R x)
    (B : C(ℝ, ℝ)) (a₀ d ε K : ℝ) (hd : 1 ≤ d) (hε : 0 < ε)
    (hshape : ∀ x, |Real.log (R x) - a₀ * d| ≤ ε * (d + |x| + 1))
    (hB : ∀ x, |B x| ≤ K + ε * |x|) :
    let F := fun x : ℝ => GreensCDRP.heat d (0 - x) * (R x * Real.exp (B x))
    let c := 2 * Real.exp (-(1 / 2 : ℝ)) / Real.sqrt (2 * Real.pi)
    Integrable F ∧ 0 < ∫ x, F x ∧
      (a₀ - ε) * d - K - 3 * ε + Real.log c - Real.log d / 2 ≤
        Real.log (∫ x, F x) ∧
      Real.log (∫ x, F x) ≤ (a₀ + ε + 2 * ε ^ 2) * d + K + ε + Real.log 2 := by
  dsimp only
  let F := fun x : ℝ => GreensCDRP.heat d (0 - x) * (R x * Real.exp (B x))
  let c := 2 * Real.exp (-(1 / 2 : ℝ)) / Real.sqrt (2 * Real.pi)
  have hd0 : 0 < d := lt_of_lt_of_le zero_lt_one hd
  have hc : 0 < c := by dsimp [c]; positivity
  have hFpos (x : ℝ) : 0 < F x :=
    mul_pos (GreensCDRP.HeatKernel.heat_pos hd0 _) (mul_pos (hpos x) (Real.exp_pos _))
  have hFm : Measurable F :=
    (((GreensCDRP.HeatKernel.continuous_heat_space d).comp
      (continuous_const.sub continuous_id)).measurable).mul (hR.mul B.continuous.measurable.exp)
  -- Combine the logarithmic shape and path envelopes before integrating.
  have hupper (x : ℝ) : F x ≤
      Real.exp ((a₀ + ε) * d + K + ε) *
        (GreensCDRP.heat d (0 - x) * Real.exp (2 * ε * |x|)) := by
    have hs := (abs_le.mp (hshape x)).2
    have hb := (le_abs_self (B x)).trans (hB x)
    have he : R x * Real.exp (B x) ≤
        Real.exp (((a₀ + ε) * d + K + ε) + 2 * ε * |x|) := by
      rw [← Real.exp_log (hpos x), ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      linarith only [hs, hb]
    calc
      F x ≤ GreensCDRP.heat d (0 - x) *
          Real.exp (((a₀ + ε) * d + K + ε) + 2 * ε * |x|) :=
        mul_le_mul_of_nonneg_left he (GreensCDRP.HeatKernel.heat_nonneg _ _)
      _ = _ := by rw [Real.exp_add]; ring
  obtain ⟨hweight, hweight_bound⟩ := green_rate_heat_envelope d ε hd0 hε.le
  have hmajor := hweight.const_mul (Real.exp ((a₀ + ε) * d + K + ε))
  have hFi : Integrable F := hmajor.mono' hFm.aestronglyMeasurable
    (ae_of_all _ fun x => by simpa only [Real.norm_eq_abs, abs_of_pos (hFpos x)] using hupper x)
  have hIupper : (∫ x, F x) ≤
      2 * Real.exp ((a₀ + ε + 2 * ε ^ 2) * d + K + ε) := by
    calc
      _ ≤ ∫ x, Real.exp ((a₀ + ε) * d + K + ε) *
          (GreensCDRP.heat d (0 - x) * Real.exp (2 * ε * |x|)) :=
        integral_mono hFi hmajor hupper
      _ = Real.exp ((a₀ + ε) * d + K + ε) *
          ∫ x, GreensCDRP.heat d (0 - x) * Real.exp (2 * ε * |x|) := integral_const_mul _ _
      _ ≤ Real.exp ((a₀ + ε) * d + K + ε) * (2 * Real.exp (2 * ε ^ 2 * d)) :=
        mul_le_mul_of_nonneg_left hweight_bound (Real.exp_nonneg _)
      _ = _ := by rw [← mul_assoc, mul_comm (Real.exp _) 2, mul_assoc, ← Real.exp_add]; congr 2; ring
  -- Restrict the lower integral to the fixed interval from the identification argument.
  have hlower (x : ℝ) (hx : x ∈ Icc (-1 : ℝ) 1) :
      Real.exp (-(1 / 2 : ℝ)) / Real.sqrt (2 * Real.pi * d) *
        Real.exp ((a₀ - ε) * d - K - 3 * ε) ≤ F x := by
    have habs : |x| ≤ 1 := abs_le.mpr hx
    have hs := (abs_le.mp (hshape x)).1
    have hb := (neg_le_abs (B x)).trans (hB x)
    have he : Real.exp ((a₀ - ε) * d - K - 3 * ε) ≤ R x * Real.exp (B x) := by
      rw [← Real.exp_log (hpos x), ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have heabs := mul_le_mul_of_nonneg_left habs hε.le
      linarith only [hs, hb, heabs]
    exact mul_le_mul (green_rate_heat_on_unit_interval d x hd hx) he
      (Real.exp_nonneg _) (GreensCDRP.HeatKernel.heat_nonneg _ _)
  have hIlower : c / Real.sqrt d * Real.exp ((a₀ - ε) * d - K - 3 * ε) ≤ ∫ x, F x := by
    have hi := setIntegral_ge_of_const_le measurableSet_Icc
      (measure_Icc_lt_top (μ := volume)).ne hlower hFi.integrableOn
    have hvol : (volume : Measure ℝ).real (Icc (-1 : ℝ) 1) = 2 := by
      rw [Real.volume_real_Icc]; norm_num
    rw [hvol, smul_eq_mul] at hi
    have hsqrt : Real.sqrt (2 * Real.pi * d) = Real.sqrt (2 * Real.pi) * Real.sqrt d :=
      Real.sqrt_mul (by positivity) d
    have heq : c / Real.sqrt d * Real.exp ((a₀ - ε) * d - K - 3 * ε) =
        2 * (Real.exp (-(1 / 2 : ℝ)) / Real.sqrt (2 * Real.pi * d) *
          Real.exp ((a₀ - ε) * d - K - 3 * ε)) := by
      dsimp [c]
      rw [hsqrt]
      ring
    exact heq.trans_le (hi.trans (setIntegral_le_integral hFi (ae_of_all _ fun x => (hFpos x).le)))
  have hIpos : 0 < ∫ x, F x := (by positivity :
    0 < c / Real.sqrt d * Real.exp ((a₀ - ε) * d - K - 3 * ε)).trans_le hIlower
  refine ⟨hFi, hIpos, ?_, ?_⟩
  · have hlog := Real.log_le_log (by positivity :
        0 < c / Real.sqrt d * Real.exp ((a₀ - ε) * d - K - 3 * ε)) hIlower
    rw [Real.log_mul (by positivity) (Real.exp_ne_zero _),
      Real.log_div hc.ne' (Real.sqrt_pos.mpr hd0).ne', Real.log_sqrt hd0.le,
      Real.log_exp] at hlog
    linarith only [hlog]
  · have hlog := Real.log_le_log hIpos hIupper
    rw [Real.log_mul (by norm_num) (Real.exp_ne_zero _), Real.log_exp] at hlog
    linarith only [hlog]

/-- The heat integral of a positive slice with the expanding-box estimate has
that same logarithmic rate. This is the full-line identification argument from
`women`, `f-la` at tilt zero, and `thm:Z-cont` (`Z-cont`), with arbitrary centering. -/
theorem green_rate_heat_integral_tendsto
    (R : ℕ → ℝ → ℝ) (hR : ∀ n, Measurable (R n))
    (hpos : ∀ n x, 0 < R n x) (B : C(ℝ, ℝ)) (a₀ : ℝ)
    (hshape : ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ (n : ℕ) (x : ℝ), (n : ℝ) + 1 ≤ (N : ℝ) → |x| ≤ (N : ℝ) →
        |Real.log (R n x) - a₀ * ((n : ℝ) + 1)| ≤ ε * (N : ℝ))
    (hB : ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ x : ℝ, |B x| ≤ K + ε * |x|) :
    let F := fun (n : ℕ) (x : ℝ) => GreensCDRP.heat ((n : ℝ) + 1) (0 - x) *
      (R n x * Real.exp (B x))
    (∀ᶠ n : ℕ in atTop, Integrable (F n) ∧ 0 < ∫ x, F n x) ∧
      Tendsto (fun n : ℕ => Real.log (∫ x, F n x) / ((n : ℝ) + 1)) atTop (𝓝 a₀) := by
  dsimp only
  let d := fun n : ℕ => (n : ℝ) + 1
  let F := fun (n : ℕ) (x : ℝ) => GreensCDRP.heat (d n) (0 - x) *
    (R n x * Real.exp (B x))
  let c := 2 * Real.exp (-(1 / 2 : ℝ)) / Real.sqrt (2 * Real.pi)
  have hd (n : ℕ) : 1 ≤ d n := by
    dsimp [d]
    exact le_add_of_nonneg_left (Nat.cast_nonneg n)
  have hd0 (n : ℕ) : 0 < d n := zero_lt_one.trans_le (hd n)
  -- Both envelopes use the same epsilon, with one threshold for the entire line.
  have hbds (ε : ℝ) (hε : 0 < ε) : ∃ K : ℝ, ∀ᶠ n : ℕ in atTop,
      (Integrable (F n) ∧ 0 < ∫ x, F n x) ∧
      (a₀ - ε) + (-K - 3 * ε + Real.log c) / d n -
          (Real.log (d n) / d n) / 2 ≤ Real.log (∫ x, F n x) / d n ∧
      Real.log (∫ x, F n x) / d n ≤
        (a₀ + ε + 2 * ε ^ 2) + (K + ε + Real.log 2) / d n := by
    obtain ⟨K, hK⟩ := hB ε hε
    refine ⟨K, ?_⟩
    filter_upwards [green_rate_box_full_line R a₀ hshape ε hε] with n hn
    obtain ⟨hi, hp, hl, hu⟩ := green_rate_integral_bounds (R n) (hR n) (hpos n)
      B a₀ (d n) ε K (hd n) hε hn hK
    refine ⟨⟨hi, hp⟩, ?_, ?_⟩
    · calc
        _ = ((a₀ - ε) * d n - K - 3 * ε + Real.log c - Real.log (d n) / 2) / d n := by
          field_simp [(hd0 n).ne']
          ring
        _ ≤ _ := div_le_div_of_nonneg_right hl (hd0 n).le
    · calc
        _ ≤ ((a₀ + ε + 2 * ε ^ 2) * d n + K + ε + Real.log 2) / d n :=
          div_le_div_of_nonneg_right hu (hd0 n).le
        _ = _ := by field_simp [(hd0 n).ne']; ring
  obtain ⟨_, hfinite⟩ := hbds 1 zero_lt_one
  refine ⟨hfinite.mono fun _ hn => hn.1, ?_⟩
  -- The interval's square-root mass costs only log(d)/d; constants cost 1/d.
  have hdt : Tendsto d atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  have hconst (C : ℝ) : Tendsto (fun n => C / d n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hdt
  have hlog : Tendsto (fun n => Real.log (d n) / d n) atTop (𝓝 0) := by
    have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp hdt
    simpa only [Function.comp_def, pow_one, one_mul, add_zero] using h
  apply tendsto_order.mpr
  constructor
  · intro b hb
    let ε := (a₀ - b) / 2
    have hε : 0 < ε := by dsimp [ε]; linarith only [hb]
    obtain ⟨K, hK⟩ := hbds ε hε
    have hl : Tendsto (fun n => (a₀ - ε) + (-K - 3 * ε + Real.log c) / d n -
        (Real.log (d n) / d n) / 2) atTop (𝓝 (a₀ - ε)) := by
      simpa only [add_zero, sub_zero, zero_div] using
        (tendsto_const_nhds.add (hconst (-K - 3 * ε + Real.log c))).sub (hlog.div_const 2)
    have hbε : b < a₀ - ε := by dsimp [ε]; linarith only [hb]
    filter_upwards [hK, hl.eventually_const_lt hbε] with n hn hlt
    exact hlt.trans_le hn.2.1
  · intro b hb
    let ε := min ((b - a₀) / 4) (1 / 2)
    have hε : 0 < ε := lt_min (by linarith only [hb]) (by norm_num)
    have hεsmall : ε ≤ 1 / 2 := min_le_right _ _
    have hεgap : ε ≤ (b - a₀) / 4 := min_le_left _ _
    have hbε : a₀ + ε + 2 * ε ^ 2 < b := by
      have hs : 0 ≤ ε * (1 / 2 - ε) := mul_nonneg hε.le (sub_nonneg.mpr hεsmall)
      nlinarith only [hs, hεgap, hb]
    obtain ⟨K, hK⟩ := hbds ε hε
    have hu : Tendsto (fun n => (a₀ + ε + 2 * ε ^ 2) + (K + ε + Real.log 2) / d n)
        atTop (𝓝 (a₀ + ε + 2 * ε ^ 2)) := by
      simpa only [add_zero] using tendsto_const_nhds.add (hconst (K + ε + Real.log 2))
    filter_upwards [hK, hu.eventually_lt_const hbε] with n hn hlt
    exact hn.2.2.trans_lt hlt

end KPZErgodicity
