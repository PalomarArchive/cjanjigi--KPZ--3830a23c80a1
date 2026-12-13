module

public import KPZHorizon.Frozen.OCY.PoissonHeat.PN
public import GreensCDRP.Frozen.Assumptions.HeatKernel
import PathLaws.Poisson.SquaredProduct
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

@[expose] public section

open Filter
open scoped Topology

namespace KPZHorizon
namespace PoissonHeat

private lemma log_remainder (u : ℝ) (hu : |u| ≤ 1 / 2) :
    |Real.log (1 + u) - u + u ^ 2 / 2| ≤ 2 * |u| ^ 3 := by
  have h := Real.abs_log_sub_add_sum_range_le (x := -u)
    (by simpa using (show |u| < 1 by linarith)) 2
  norm_num [Finset.sum_range_succ] at h
  have hd : 0 < 1 - |u| := by linarith
  calc
    _ = |-u + u ^ 2 / 2 + Real.log (1 - -u)| := by
      rw [sub_neg_eq_add]; congr 1; ring
    _ ≤ |u| ^ 3 / (1 - |u|) := by simpa using h
    _ ≤ _ := by
      apply (div_le_iff₀ hd).2
      nlinarith [pow_nonneg (abs_nonneg u) 3]

private lemma log_mass (n : ℕ) (hn : 0 < n) (L R : ℝ) (hL : 0 < L) (hR : 0 < R) :
    Real.log (Real.sqrt R * (Real.exp (-L) * L ^ n / (n.factorial : ℝ))) =
      -Real.log (Stirling.stirlingSeq n) - Real.log (2 * (n : ℝ) / R) / 2 +
        (n : ℝ) * (Real.log (1 + (L - n) / n) - (L - n) / n) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hf := Stirling.log_stirlingSeq_formula n
  rw [Real.log_div hnR.ne' (Real.exp_ne_zero _), Real.log_exp] at hf
  have hu : 1 + (L - n) / n = L / n := by field_simp; ring
  rw [Real.log_mul (by positivity) (by positivity), Real.log_sqrt hR.le,
    Real.log_div (by positivity) (by positivity),
    Real.log_mul (Real.exp_ne_zero _) (by positivity), Real.log_exp, Real.log_pow,
    hu, Real.log_div hL.ne' hnR.ne',
    Real.log_div (by positivity) hR.ne']
  rw [Real.log_mul (by norm_num) hnR.ne'] at hf ⊢
  rw [show (n : ℝ) * (Real.log L - Real.log n - (L - n) / n) =
      (n : ℝ) * (Real.log L - Real.log n) - (L - n) by
        field_simp]
  linarith

/-- H `lem:moment_bd (i)`, `itm:pNptwise`, KH-E43: the real-endpoint Poisson
kernel converges to the heat kernel, retaining both endpoint floors. -/
theorem pN_tendsto_heat_impl (s x t y : ℝ) (hst : s < t) :
    Tendsto (fun N : ℕ+ => pN N t y s x) atTop
      (𝓝 (GreensCDRP.heat (t - s) (y - x))) := by
  let a := t - s
  let b := y - x
  have ha : 0 < a := sub_pos.mpr hst
  let d : ℕ+ → ℤ := fun N => ⌊t * (N : ℝ)⌋ - ⌊s * (N : ℝ)⌋
  let n : ℕ+ → ℕ := fun N => (d N).toNat
  let L : ℕ+ → ℝ := fun N => a * (N : ℝ) + Real.sqrt (N : ℝ) * b
  have hN : Tendsto (fun N : ℕ+ => (N : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp tendsto_PNat_val_atTop_atTop
  have hNi : Tendsto (fun N : ℕ+ => (N : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hN
  have hSi : Tendsto (fun N : ℕ+ => (Real.sqrt (N : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hN)
  -- The two floor errors have a uniformly bounded difference.
  have herr : ∀ N : ℕ+, |(d N : ℝ) - a * (N : ℝ)| ≤ 2 := by
    intro N
    have ht := Int.floor_le (t * (N : ℝ))
    have ht' := Int.lt_floor_add_one (t * (N : ℝ))
    have hs := Int.floor_le (s * (N : ℝ))
    have hs' := Int.lt_floor_add_one (s * (N : ℝ))
    dsimp [d, a]
    rw [Int.cast_sub]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have he0 : Tendsto (fun N => ((d N : ℝ) - a * (N : ℝ)) / (N : ℝ))
      atTop (𝓝 0) := by
    apply (tendsto_zero_iff_abs_tendsto_zero _).2
    apply squeeze_zero (fun _ => abs_nonneg _) (fun N => ?_)
      (by simpa [div_eq_mul_inv] using hNi.const_mul 2)
    rw [abs_div, abs_of_pos (show (0 : ℝ) < N by positivity)]
    exact div_le_div_of_nonneg_right (herr N) (by positivity)
  have hd : Tendsto (fun N => (d N : ℝ) / (N : ℝ)) atTop (𝓝 a) := by
    convert he0.add_const a using 1
    · ext N; field_simp; ring
    · simp
  have hdp : ∀ᶠ N in atTop, 0 < d N := by
    filter_upwards [hd.eventually_const_lt ha] with N h
    have : (0 : ℝ) < d N := (div_pos_iff_of_pos_right (by positivity)).mp h
    exact_mod_cast this
  have hcast : ∀ᶠ N in atTop, (n N : ℝ) = (d N : ℝ) := by
    filter_upwards [hdp] with N h
    dsimp [n]
    exact_mod_cast Int.toNat_of_nonneg h.le
  have hn : Tendsto (fun N => (n N : ℝ) / (N : ℝ)) atTop (𝓝 a) :=
    hd.congr' (hcast.mono fun _ h => by dsimp only; rw [h])
  have hnTop : Tendsto n atTop atTop := by
    apply (tendsto_natCast_atTop_iff (R := ℝ)).1
    apply (hn.pos_mul_atTop ha hN).congr'
    exact Eventually.of_forall fun N => by field_simp
  -- Dividing the bounded floor error by sqrt N leaves the spatial displacement.
  have heS : Tendsto (fun N => ((d N : ℝ) - a * (N : ℝ)) /
      Real.sqrt (N : ℝ)) atTop (𝓝 0) := by
    apply (tendsto_zero_iff_abs_tendsto_zero _).2
    apply squeeze_zero (fun _ => abs_nonneg _) (fun N => ?_)
      (by simpa [div_eq_mul_inv] using hSi.const_mul 2)
    rw [abs_div, abs_of_pos (show 0 < Real.sqrt (N : ℝ) by positivity)]
    exact div_le_div_of_nonneg_right (herr N) (by positivity)
  have hz : Tendsto (fun N => (L N - (n N : ℝ)) / Real.sqrt (N : ℝ))
      atTop (𝓝 b) := by
    have h : Tendsto (fun N => b - ((d N : ℝ) - a * (N : ℝ)) /
        Real.sqrt (N : ℝ)) atTop (𝓝 b) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := b)).sub heS
    apply h.congr'
    filter_upwards [hcast] with N h
    dsimp [L]; rw [h]
    field_simp; ring
  have hLN : Tendsto (fun N => L N / (N : ℝ)) atTop (𝓝 a) := by
    have h := (hSi.const_mul b).add_const a
    simp only [mul_zero, zero_add] at h
    apply h.congr'
    exact Eventually.of_forall fun N => by
      have hs := Real.sq_sqrt (show (0 : ℝ) ≤ N by positivity)
      dsimp [L]; field_simp
      nlinarith only [congrArg (fun z : ℝ => b * z) hs]
  have hLp : ∀ᶠ N in atTop, 0 < L N := by
    filter_upwards [hLN.eventually_const_lt ha] with N h
    exact (div_pos_iff_of_pos_right (by positivity)).mp h
  let u : ℕ+ → ℝ := fun N => (L N - (n N : ℝ)) / (n N : ℝ)
  have hnp : ∀ᶠ N in atTop, 0 < (n N : ℝ) := by
    filter_upwards [hn.eventually_const_lt ha] with N h
    exact (div_pos_iff_of_pos_right (by positivity)).mp h
  have hu : Tendsto u atTop (𝓝 0) := by
    have h := (hz.mul hSi).div hn ha.ne'
    simp only [mul_zero, zero_div] at h
    apply h.congr'
    filter_upwards [hnp] with N h
    have hs := Real.sq_sqrt (show (0 : ℝ) ≤ N by positivity)
    dsimp [u]; field_simp
    rw [hs]
  -- The quadratic term survives and the cubic remainder vanishes.
  have hquad : Tendsto (fun N => (n N : ℝ) * u N ^ 2) atTop (𝓝 (b ^ 2 / a)) := by
    apply ((hz.pow 2).div hn ha.ne').congr'
    filter_upwards [hnp] with N h
    dsimp [u]
    rw [div_pow, Real.sq_sqrt (show (0 : ℝ) ≤ N by positivity)]
    field_simp
  have huHalf : ∀ᶠ N in atTop, |u N| ≤ 1 / 2 :=
    (hu.abs.eventually_lt_const (by norm_num)).mono fun _ h => h.le
  have herror : Tendsto (fun N => (n N : ℝ) *
      (Real.log (1 + u N) - u N + u N ^ 2 / 2)) atTop (𝓝 0) := by
    apply (tendsto_zero_iff_abs_tendsto_zero _).2
    apply squeeze_zero' (g := fun N => 2 * ((n N : ℝ) * u N ^ 2) * |u N|)
      (Eventually.of_forall fun _ => abs_nonneg _)
    · filter_upwards [huHalf] with N h
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      calc
        _ ≤ (n N : ℝ) * (2 * |u N| ^ 3) :=
          mul_le_mul_of_nonneg_left (log_remainder _ h) (Nat.cast_nonneg _)
        _ = _ := by rw [pow_succ, sq_abs]; ring
    · simpa using (hquad.const_mul 2).mul hu.abs
  have hexponent : Tendsto (fun N => (n N : ℝ) * (Real.log (1 + u N) - u N))
      atTop (𝓝 (-(b ^ 2) / (2 * a))) := by
    convert herror.sub (hquad.div_const 2) using 1
    · ext N; ring
    · congr 1; field_simp; ring
  -- Stirling supplies the prefactor; the linear terms cancel exactly.
  have hstirling := (Stirling.tendsto_stirlingSeq_sqrt_pi.comp hnTop).log (by positivity)
  have hpref := (hn.const_mul 2).log (by positivity : 2 * a ≠ 0)
  have hlog := (hstirling.neg.sub (hpref.div_const 2)).add hexponent
  have hexp := (Real.continuous_exp.tendsto _).comp hlog
  have htarget : Real.exp (-Real.log (Real.sqrt Real.pi) - Real.log (2 * a) / 2 +
      -(b ^ 2) / (2 * a)) = GreensCDRP.heat a b := by
    have heq : -Real.log (Real.sqrt Real.pi) - Real.log (2 * a) / 2 =
        -Real.log (Real.sqrt (2 * Real.pi * a)) := by
      rw [Real.log_sqrt Real.pi_pos.le, Real.log_sqrt (by positivity),
        Real.log_mul (by norm_num) ha.ne',
        Real.log_mul (by positivity : 2 * Real.pi ≠ 0) ha.ne',
        Real.log_mul (by norm_num) Real.pi_pos.ne']
      ring
    rw [heq, Real.exp_add, Real.exp_neg, Real.exp_log (by positivity)]
    simp only [GreensCDRP.heat, Set.indicator_of_mem (Set.mem_Ioi.mpr ha), mul_one]
  rw [htarget] at hexp
  apply hexp.congr'
  filter_upwards [hdp, hLp, hnp] with N hdN hL hnN
  have hnNat : 0 < n N := by exact_mod_cast hnN
  dsimp only [Function.comp_apply]
  rw [show 2 * ((n N : ℝ) / (N : ℝ)) = 2 * (n N : ℝ) / (N : ℝ) by ring]
  dsimp only [u]
  rw [← log_mass (n N) hnNat (L N) (N : ℝ) hL (by positivity)]
  rw [Real.exp_log (by positivity)]
  dsimp [pN, n, d, L, a, b]
  rw [PathLaws.Poisson.q_formula _ _ hdN.le hL.le]

end PoissonHeat
end KPZHorizon

end
