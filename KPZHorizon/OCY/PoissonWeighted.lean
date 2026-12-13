module

public import KPZHorizon.Frozen.OCY.PoissonHeat.PN
public import GreensCDRP.Frozen.Assumptions.HeatKernel
public import PathLaws.Gamma.IntegerShapeLimit
import PathLaws.Poisson.SquaredProduct
import Mathlib.Tactic

/-! The two exponentially tilted Poisson half-line integrals in H `int1c`--`int3c`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

namespace KPZHorizon.PoissonWeighted

/-- H `int3c`, KH-E44: each tilted Poisson half-line integral is a Gamma CDF
or its complementary tail, with the reciprocal tilt factor retained. -/
theorem tilted_q_halfline (n M : ℕ) (hM : 1 ≤ M) (s b c : ℝ) (hs : 0 < s)
    (hr : 0 < (M : ℝ) + c / s) :
    Integrable (fun x : ℝ => Real.exp (c * x) *
      (s * PathLaws.Poisson.q (n : ℤ) (s * (b - x))) ^ M) ∧
      (∫ x in Ioi (0 : ℝ), Real.exp (c * x) *
        (s * PathLaws.Poisson.q (n : ℤ) (s * (b - x))) ^ M) =
        (s ^ (M - 1) * Real.exp (c * b) * ((M * n).factorial : ℝ) /
          ((n.factorial : ℝ) ^ M * ((M : ℝ) + c / s) ^ (M * n + 1))) *
            cdf (gammaMeasure ((M * n : ℕ) + 1) 1)
              (((M : ℝ) + c / s) * s * b) ∧
      (∫ x in Iic (0 : ℝ), Real.exp (c * x) *
        (s * PathLaws.Poisson.q (n : ℤ) (s * (b - x))) ^ M) =
        (s ^ (M - 1) * Real.exp (c * b) * ((M * n).factorial : ℝ) /
          ((n.factorial : ℝ) ^ M * ((M : ℝ) + c / s) ^ (M * n + 1))) *
            (1 - cdf (gammaMeasure ((M * n : ℕ) + 1) 1)
              (((M : ℝ) + c / s) * s * b)) := by
  let r := (M : ℝ) + c / s
  let k := M * n
  let K := s ^ M * Real.exp (c * b) * (k.factorial : ℝ) /
    ((n.factorial : ℝ) ^ M * r ^ k)
  have hMn : M ≠ 0 := by omega
  have hr0 : r ≠ 0 := hr.ne'
  -- Exponential tilting changes the Gamma rate from M to M+c/s.
  have hd (x : ℝ) : Real.exp (c * x) *
      (s * PathLaws.Poisson.q (n : ℤ) (s * (b - x))) ^ M =
        K * gammaPDFReal ((k : ℝ) + 1) 1 ((r * s) * (b - x)) := by
    by_cases hx : x ≤ b
    · have hL : 0 ≤ s * (b - x) := mul_nonneg hs.le (sub_nonneg.mpr hx)
      have he : Real.exp (c * x) * Real.exp (-(s * (b - x))) ^ M =
          Real.exp (c * b) * Real.exp (-((r * s) * (b - x))) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
        congr 1
        dsimp [r]
        field_simp
        ring
      rw [PathLaws.Poisson.q_formula _ _ (by positivity) hL,
        Int.toNat_natCast, gammaPDFReal, ite_eq_left (mul_nonneg (mul_pos hr hs).le (sub_nonneg.mpr hx)),
        Real.one_rpow, Real.Gamma_nat_eq_factorial, add_sub_cancel_right, Real.rpow_natCast,
        one_mul]
      have hp : ((s * (b - x)) ^ n) ^ M = (s * (b - x)) ^ k := by
        rw [← pow_mul, Nat.mul_comm n M]
      rw [mul_pow, div_pow, mul_pow]
      calc
        _ = s ^ M * (Real.exp (c * x) * Real.exp (-(s * (b - x))) ^ M) *
            (s * (b - x)) ^ k / (n.factorial : ℝ) ^ M := by rw [hp]; ring
        _ = _ := by
          rw [he, show (r * s) * (b - x) = r * (s * (b - x)) by ring, mul_pow]
          dsimp [K]
          field_simp [hr0]
          rw [← mul_pow, ← mul_pow]
          congr 1
          ring
    · have hL : s * (b - x) < 0 := mul_neg_of_pos_of_neg hs (by linarith)
      have hq : PathLaws.Poisson.q (n : ℤ) (s * (b - x)) = 0 := by
        rw [PathLaws.Poisson.q, dite_eq_right (by
          intro h
          exact (not_le_of_gt hL) h.2)]
      rw [hq, mul_zero, zero_pow hMn, mul_zero,
        gammaPDFReal, ite_eq_right (not_le_of_gt (mul_neg_of_pos_of_neg (mul_pos hr hs)
          (by linarith))), mul_zero]
  have hh := PathLaws.Gamma.IntegerShapeLimit.gammaPDFReal_affine_halfline k (r * s) b (mul_pos hr hs)
  have hi : Integrable (fun x : ℝ => Real.exp (c * x) *
      (s * PathLaws.Poisson.q (n : ℤ) (s * (b - x))) ^ M) := by
    simpa only [hd] using hh.1.const_mul K
  have hK : K * (r * s)⁻¹ = s ^ (M - 1) * Real.exp (c * b) * (k.factorial : ℝ) /
      ((n.factorial : ℝ) ^ M * r ^ (k + 1)) := by
    have hp : s ^ M = s ^ (M - 1) * s := by
      rw [← pow_succ, Nat.sub_add_cancel hM]
    dsimp [K]
    rw [hp, pow_succ]
    field_simp
  refine ⟨hi, ?_, ?_⟩
  · simp only [hd, integral_const_mul, hh.2.1, ← mul_assoc, hK]
    rfl
  · simp only [hd, integral_const_mul, hh.2.2, ← mul_assoc, hK]
    rfl

private lemma floor_limits (t : ℝ) (ht : 0 < t) :
    let n : ℕ+ → ℕ := fun N => (⌊t * (N : ℝ)⌋ : ℤ).toNat
    (∀ N, |(n N : ℝ) - t * (N : ℝ)| ≤ 1) ∧
      Tendsto (fun N => (n N : ℝ) / (N : ℝ)) atTop (𝓝 t) ∧
      Tendsto n atTop atTop := by
  dsimp only
  let n : ℕ+ → ℕ := fun N => (⌊t * (N : ℝ)⌋ : ℤ).toNat
  have hN : Tendsto (fun N : ℕ+ => (N : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp tendsto_PNat_val_atTop_atTop
  have herr (N : ℕ+) : |(n N : ℝ) - t * (N : ℝ)| ≤ 1 := by
    have hc : (n N : ℝ) = (⌊t * (N : ℝ)⌋ : ℤ) := by
      exact_mod_cast Int.toNat_of_nonneg (Int.floor_nonneg.mpr (by positivity : 0 ≤ t * (N : ℝ)))
    rw [hc]
    exact abs_le.2 ⟨by linarith [Int.lt_floor_add_one (t * (N : ℝ))],
      by linarith [Int.floor_le (t * (N : ℝ))]⟩
  have he : Tendsto (fun N => ((n N : ℝ) - t * (N : ℝ)) / (N : ℝ)) atTop (𝓝 0) := by
    apply (tendsto_zero_iff_abs_tendsto_zero _).2
    apply squeeze_zero (fun _ => abs_nonneg _) (fun N => ?_)
      (tendsto_inv_atTop_zero.comp hN)
    rw [abs_div, abs_of_pos (show (0 : ℝ) < N by positivity)]
    change |(n N : ℝ) - t * (N : ℝ)| / (N : ℝ) ≤ (N : ℝ)⁻¹
    rw [← one_div]
    exact div_le_div_of_nonneg_right (herr N) (by positivity)
  have hn : Tendsto (fun N => (n N : ℝ) / (N : ℝ)) atTop (𝓝 t) := by
    convert! he.add_const t using 1
    · ext N
      field_simp
      ring
    · simp only [zero_add]
  refine ⟨herr, hn, ?_⟩
  change Tendsto n atTop atTop
  apply (tendsto_natCast_atTop_iff (R := ℝ)).1
  apply (hn.pos_mul_atTop ht hN).congr'
  exact Eventually.of_forall fun N => by field_simp

/-- H `int3c`, KH-E44: the corrected reciprocal factorial prefactor has the
Gaussian exponential-tilt limit, for either sign of the tilt. -/
theorem tilted_prefactor_tendsto (t y c : ℝ) (ht : 0 < t) (M : ℕ) (hM : 1 ≤ M) :
    Tendsto (fun N : ℕ+ =>
      Real.sqrt (N : ℝ) ^ (M - 1) * Real.exp (c * (y + t * Real.sqrt (N : ℝ))) *
        ((M * (⌊t * (N : ℝ)⌋ : ℤ).toNat).factorial : ℝ) /
          (((⌊t * (N : ℝ)⌋ : ℤ).toNat.factorial : ℝ) ^ M *
            ((M : ℝ) + c / Real.sqrt (N : ℝ)) ^
              (M * (⌊t * (N : ℝ)⌋ : ℤ).toNat + 1))) atTop
      (𝓝 ((Real.sqrt Real.pi / Real.sqrt Real.pi ^ M) *
        (Real.sqrt (M : ℝ) / M) * (Real.sqrt (2 * t))⁻¹ ^ (M - 1) *
          Real.exp (c * y + c ^ 2 * t / (2 * M)))) := by
  let n : ℕ+ → ℕ := fun N => (⌊t * (N : ℝ)⌋ : ℤ).toNat
  let k : ℕ+ → ℕ := fun N => M * n N
  let u : ℕ+ → ℝ := fun N => c / ((M : ℝ) * Real.sqrt (N : ℝ))
  let r : ℕ+ → ℝ := fun N => (M : ℝ) + c / Real.sqrt (N : ℝ)
  have hMR : 0 < (M : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hM)
  obtain ⟨herr, hn, hnTop⟩ := floor_limits t ht
  change (∀ N, |(n N : ℝ) - t * (N : ℝ)| ≤ 1) at herr
  change Tendsto (fun N => (n N : ℝ) / (N : ℝ)) atTop (𝓝 t) at hn
  change Tendsto n atTop atTop at hnTop
  have hN : Tendsto (fun N : ℕ+ => (N : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp tendsto_PNat_val_atTop_atTop
  have hSi : Tendsto (fun N : ℕ+ => (Real.sqrt (N : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hN)
  have hu : Tendsto u atTop (𝓝 0) := by
    convert! (hSi.const_mul (c / M)) using 1
    · ext N; dsimp [u]; field_simp
    · simp only [mul_zero]
  have hr : Tendsto r atTop (𝓝 (M : ℝ)) := by
    simpa only [r, div_eq_mul_inv, mul_zero, add_zero] using
      (hSi.const_mul c).const_add (M : ℝ)
  have hnp : ∀ᶠ N in atTop, 0 < n N := hnTop.eventually (eventually_gt_atTop 0)
  have hrp : ∀ᶠ N in atTop, 0 < r N := hr.eventually_const_lt hMR
  have hkTop : Tendsto k atTop atTop :=
    tendsto_atTop_mono (fun N => Nat.le_mul_of_pos_left (n N) (by omega)) hnTop
  -- The floor error contributes only a vanishing linear correction.
  have heS : Tendsto (fun N => ((n N : ℝ) - t * (N : ℝ)) /
      Real.sqrt (N : ℝ)) atTop (𝓝 0) := by
    apply (tendsto_zero_iff_abs_tendsto_zero _).2
    apply squeeze_zero (fun _ => abs_nonneg _) (fun N => ?_) hSi
    rw [abs_div, abs_of_pos (show 0 < Real.sqrt (N : ℝ) by positivity), ← one_div]
    exact div_le_div_of_nonneg_right (herr N) (by positivity)
  have hlin : Tendsto (fun N : ℕ+ => c * t * Real.sqrt (N : ℝ) - (k N : ℝ) * u N)
      atTop (𝓝 0) := by
    convert! heS.const_mul (-c) using 1
    · ext N
      have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ N by positivity)
      dsimp [k, u]; push_cast
      field_simp
      nlinarith only [congrArg (fun z : ℝ => c * t * z) hsq]
    · simp only [mul_zero]
  have hquad : Tendsto (fun N => (k N : ℝ) * u N ^ 2) atTop (𝓝 (c ^ 2 * t / M)) := by
    convert! hn.const_mul (c ^ 2 / M) using 1
    · ext N
      dsimp [k, u]; push_cast
      rw [div_pow, mul_pow, Real.sq_sqrt (show (0 : ℝ) ≤ N by positivity)]
      field_simp
    · congr 1; ring
  -- The cubic logarithmic remainder vanishes after multiplication by the shape.
  have hhalf : ∀ᶠ N in atTop, |u N| ≤ 1 / 2 :=
    (hu.abs.eventually_lt_const (by norm_num)).mono fun _ h => h.le
  have hrem : Tendsto (fun N => (k N : ℝ) *
      (Real.log (1 + u N) - u N + u N ^ 2 / 2)) atTop (𝓝 0) := by
    apply (tendsto_zero_iff_abs_tendsto_zero _).2
    apply squeeze_zero' (g := fun N => 2 * ((k N : ℝ) * u N ^ 2) * |u N|)
      (Eventually.of_forall fun _ => abs_nonneg _)
    · filter_upwards [hhalf] with N h
      have hb := Real.abs_log_sub_add_sum_range_le (x := -u N)
        (by simpa only [abs_neg] using (show |u N| < 1 by linarith)) 2
      norm_num [Finset.sum_range_succ] at hb
      have hb' : |Real.log (1 + u N) - u N + u N ^ 2 / 2| ≤ 2 * |u N| ^ 3 := by
        have he : Real.log (1 + u N) - u N + u N ^ 2 / 2 =
            -u N + u N ^ 2 / 2 + Real.log (1 - -u N) := by rw [sub_neg_eq_add]; ring
        rw [he, sub_neg_eq_add]
        apply hb.trans
        apply (div_le_iff₀ (by linarith : 0 < 1 - |u N|)).2
        nlinarith [pow_nonneg (abs_nonneg (u N)) 3]
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      calc
        _ ≤ (k N : ℝ) * (2 * |u N| ^ 3) :=
          mul_le_mul_of_nonneg_left hb' (Nat.cast_nonneg _)
        _ = _ := by rw [pow_succ, sq_abs]; ring
    · simpa only [abs_zero, mul_zero] using (hquad.const_mul 2).mul hu.abs
  have hexponent : Tendsto (fun N : ℕ+ => c * y + c * t * Real.sqrt (N : ℝ) -
      (k N : ℝ) * Real.log (1 + u N)) atTop (𝓝 (c * y + c ^ 2 * t / (2 * M))) := by
    convert! ((hlin.sub hrem).add (hquad.div_const 2)).const_add (c * y) using 1
    · ext N; ring
    · congr 1; field_simp; ring
  have hscale : Tendsto (fun N : ℕ+ => Real.sqrt (N : ℝ) /
      Real.sqrt (2 * (n N : ℝ))) atTop (𝓝 ((Real.sqrt (2 * t))⁻¹)) := by
    have h := ((Real.continuous_sqrt.tendsto (2 * t)).comp (hn.const_mul 2)).inv₀
      (by positivity : Real.sqrt (2 * t) ≠ 0)
    apply h.congr'
    filter_upwards [hnp] with N hnN
    change (Real.sqrt (2 * ((n N : ℝ) / (N : ℝ))))⁻¹ = _
    have he : Real.sqrt (2 * ((n N : ℝ) / (N : ℝ))) =
        Real.sqrt (2 * (n N : ℝ)) / Real.sqrt (N : ℝ) := by
      rw [show 2 * ((n N : ℝ) / (N : ℝ)) = 2 * (n N : ℝ) / (N : ℝ) by ring,
        Real.sqrt_div (by positivity)]
    rw [he, inv_div]
  have hSt := (Stirling.tendsto_stirlingSeq_sqrt_pi.comp hkTop).div
    ((Stirling.tendsto_stirlingSeq_sqrt_pi.comp hnTop).pow M) (by positivity)
  have hB := (hSt.mul ((tendsto_const_nhds (x := Real.sqrt (M : ℝ))).div hr hMR.ne')).mul
    (hscale.pow (M - 1))
  have hfinal := hB.mul ((Real.continuous_exp.tendsto _).comp hexponent)
  apply hfinal.congr'
  filter_upwards [hnp, hrp] with N hnN hrN
  have hratio := PathLaws.Gamma.IntegerShapeLimit.gamma_factorial_ratio_stirling (n N) M hnN hM
    (Real.sqrt (N : ℝ)) (r N) (by positivity) hrN
  have hpow : ((M : ℝ) / r N) ^ k N =
      Real.exp (-((k N : ℝ) * Real.log (1 + u N))) := by
    have he : 1 + u N = r N / M := by dsimp [u, r]; field_simp
    rw [he, Real.exp_neg, Real.exp_nat_mul, Real.exp_log (div_pos hrN hMR), ← inv_pow, inv_div]
  have he : c * (y + t * Real.sqrt (N : ℝ)) - (k N : ℝ) * Real.log (1 + u N) =
      c * y + c * t * Real.sqrt (N : ℝ) - (k N : ℝ) * Real.log (1 + u N) := by ring
  simp only [Function.comp_apply, Pi.div_apply]
  rw [← he, Real.exp_sub]
  simp only [div_eq_mul_inv]
  rw [← Real.exp_neg, ← hpow]
  dsimp only [n, k, r] at hratio ⊢
  convert! congrArg (fun z : ℝ => Real.exp (c * (y + t * Real.sqrt (N : ℝ))) * z) hratio.symm using 1 <;> ring

/-- H `gammaexp` and `int3c`, KH-E44: the moving Gamma upper limit in the
tilted Poisson integral converges to its Gaussian CDF value. -/
theorem tilted_gamma_cdf_tendsto (t y c : ℝ) (ht : 0 < t) (M : ℕ) (hM : 1 ≤ M) :
    Tendsto (fun N : ℕ+ => cdf (gammaMeasure
      (((M * (⌊t * (N : ℝ)⌋ : ℤ).toNat : ℕ) : ℝ) + 1) 1)
        (((M : ℝ) + c / Real.sqrt (N : ℝ)) * (t * (N : ℝ) + Real.sqrt (N : ℝ) * y)))
      atTop (𝓝 (cdf (gaussianReal 0 1)
        (Real.sqrt 2 * (((M : ℝ) * y + c * t) / Real.sqrt (2 * M * t))))) := by
  let n : ℕ+ → ℕ := fun N => (⌊t * (N : ℝ)⌋ : ℤ).toNat
  let k : ℕ+ → ℕ := fun N => M * n N
  let U : ℕ+ → ℝ := fun N => ((M : ℝ) + c / Real.sqrt (N : ℝ)) *
    (t * (N : ℝ) + Real.sqrt (N : ℝ) * y)
  have hMR : 0 < (M : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hM)
  obtain ⟨herr, hn, hnTop⟩ := floor_limits t ht
  change (∀ N, |(n N : ℝ) - t * (N : ℝ)| ≤ 1) at herr
  change Tendsto (fun N => (n N : ℝ) / (N : ℝ)) atTop (𝓝 t) at hn
  change Tendsto n atTop atTop at hnTop
  have hkTop : Tendsto k atTop atTop :=
    tendsto_atTop_mono (fun N => Nat.le_mul_of_pos_left (n N) (by omega)) hnTop
  have hN : Tendsto (fun N : ℕ+ => (N : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp tendsto_PNat_val_atTop_atTop
  have hSi : Tendsto (fun N : ℕ+ => (Real.sqrt (N : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hN)
  have heS : Tendsto (fun N => ((n N : ℝ) - t * (N : ℝ)) /
      Real.sqrt (N : ℝ)) atTop (𝓝 0) := by
    apply (tendsto_zero_iff_abs_tendsto_zero _).2
    apply squeeze_zero (fun _ => abs_nonneg _) (fun N => ?_) hSi
    rw [abs_div, abs_of_pos (show 0 < Real.sqrt (N : ℝ) by positivity), ← one_div]
    exact div_le_div_of_nonneg_right (herr N) (by positivity)
  have hnum : Tendsto (fun N => (U N - (k N : ℝ)) / Real.sqrt (N : ℝ)) atTop
      (𝓝 ((M : ℝ) * y + c * t)) := by
    convert! ((heS.const_mul (-(M : ℝ))).add (hSi.const_mul (c * y))).add_const
      ((M : ℝ) * y + c * t) using 1
    · ext N
      have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ N by positivity)
      dsimp [U, k]; push_cast
      field_simp
      nlinarith only [congrArg (fun z : ℝ => c * t * z) hsq]
    · simp only [mul_zero, add_zero, zero_add]
  have hden : Tendsto (fun N => Real.sqrt (2 * (k N : ℝ) / (N : ℝ))) atTop
      (𝓝 (Real.sqrt (2 * M * t))) := by
    convert! (Real.continuous_sqrt.tendsto (2 * M * t)).comp (hn.const_mul (2 * (M : ℝ))) using 1
    ext N; dsimp [k]; push_cast; congr 1; ring
  have hz : Tendsto (fun N => (U N - (k N : ℝ)) / Real.sqrt (2 * (k N : ℝ))) atTop
      (𝓝 (((M : ℝ) * y + c * t) / Real.sqrt (2 * M * t))) := by
    apply (hnum.div hden (by positivity)).congr'
    exact Eventually.of_forall fun N => by
      simp only [Pi.div_apply]
      rw [Real.sqrt_div (by positivity)]
      field_simp
  have hh := PathLaws.Gamma.IntegerShapeLimit.integerShapeCdf_tendsto_filter k
    (fun N => (U N - (k N : ℝ)) / Real.sqrt (2 * (k N : ℝ))) _ hkTop hz
  apply hh.congr'
  filter_upwards [hkTop.eventually (eventually_gt_atTop 0)] with N hkN
  unfold PathLaws.Gamma.integerShapeCdf
  change cdf (gammaMeasure ((k N : ℝ) + 1) 1)
    ((k N : ℝ) + (U N - (k N : ℝ)) / Real.sqrt (2 * (k N : ℝ)) *
      Real.sqrt (2 * (k N : ℝ))) = cdf (gammaMeasure ((k N : ℝ) + 1) 1) (U N)
  congr 1
  have hp : 0 < Real.sqrt (2 * (k N : ℝ)) := by positivity
  field_simp
  ring

/-- H `int1c` and `int2c`, KH-E44: completing the square evaluates the two
exponentially tilted heat-kernel half-line integrals. -/
theorem tilted_heat_halfline (t y c : ℝ) (ht : 0 < t) (M : ℕ) (hM : 1 ≤ M) :
    let A := (Real.sqrt Real.pi / Real.sqrt Real.pi ^ M) *
      (Real.sqrt (M : ℝ) / M) * (Real.sqrt (2 * t))⁻¹ ^ (M - 1) *
        Real.exp (c * y + c ^ 2 * t / (2 * M))
    let F := cdf (gaussianReal 0 1)
      (Real.sqrt 2 * (((M : ℝ) * y + c * t) / Real.sqrt (2 * M * t)))
    Integrable (fun x : ℝ => Real.exp (c * x) * GreensCDRP.heat t (y - x) ^ M) ∧
      (∫ x in Ioi (0 : ℝ), Real.exp (c * x) * GreensCDRP.heat t (y - x) ^ M) = A * F ∧
      (∫ x in Iic (0 : ℝ), Real.exp (c * x) * GreensCDRP.heat t (y - x) ^ M) = A * (1 - F) := by
  let D := (Real.sqrt Real.pi / Real.sqrt Real.pi ^ M) *
    (Real.sqrt (M : ℝ) / M) * (Real.sqrt (2 * t))⁻¹ ^ (M - 1)
  let d := Real.sqrt 2 * (M : ℝ) / Real.sqrt (2 * M * t)
  let b := y + c * t / M
  let E := c * y + c ^ 2 * t / (2 * M)
  have hMR : 0 < (M : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hM)
  have hd : 0 < d := by dsimp [d]; positivity
  have hd2 : d ^ 2 = (M : ℝ) / t := by
    dsimp [d]
    rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by positivity)]
    field_simp
  have hcoef : D * d = Real.sqrt (2 * Real.pi) / Real.sqrt (2 * Real.pi * t) ^ M := by
    have hroot : Real.sqrt (2 * M * t) = Real.sqrt (M : ℝ) * Real.sqrt (2 * t) := by
      rw [← Real.sqrt_mul hMR.le]; congr 1; ring
    have hheat : Real.sqrt (2 * Real.pi * t) = Real.sqrt Real.pi * Real.sqrt (2 * t) := by
      rw [← Real.sqrt_mul Real.pi_pos.le]; congr 1; ring
    have hpow : Real.sqrt (2 * t) ^ M = Real.sqrt (2 * t) ^ (M - 1) * Real.sqrt (2 * t) := by
      rw [← pow_succ, Nat.sub_add_cancel hM]
    have hpi : Real.sqrt (2 * Real.pi) = Real.sqrt 2 * Real.sqrt Real.pi :=
      Real.sqrt_mul (by norm_num) _
    dsimp [D, d]
    rw [hroot, hheat, hpi, mul_pow, hpow, inv_pow]
    field_simp
  have hdb : d * b = Real.sqrt 2 * (((M : ℝ) * y + c * t) / Real.sqrt (2 * M * t)) := by
    dsimp [d, b]; field_simp
  have hCDF (z : ℝ) : cdf (gaussianReal 0 1) z = ∫ x in Iic z, gaussianPDFReal 0 1 x := by
    rw [cdf_eq_real, gaussianReal_of_var_ne_zero 0 (by norm_num), measureReal_def,
      withDensity_apply _ measurableSet_Iic]
    refine (integral_eq_lintegral_of_nonneg_ae ?_ ?_).symm
    · exact ae_of_all _ fun x => gaussianPDFReal_nonneg _ _ x
    · fun_prop
  have hh := PathLaws.Gamma.IntegerShapeLimit.affine_density_halfline (gaussianPDFReal 0 1) (cdf (gaussianReal 0 1))
    (integrable_gaussianPDFReal _ _) (integral_gaussianPDFReal_eq_one _ (by norm_num)) hCDF d b hd
  -- The quadratic exponent is exactly the centered Gaussian exponent.
  have he (x : ℝ) : c * x + (M : ℝ) * (-(y - x) ^ 2 / (2 * t)) =
      E - (d * (b - x)) ^ 2 / 2 := by
    rw [mul_pow, hd2]
    dsimp [b, E]; field_simp; ring
  have hfun (x : ℝ) : Real.exp (c * x) * GreensCDRP.heat t (y - x) ^ M =
      (D * d * Real.exp E) * gaussianPDFReal 0 1 (d * (b - x)) := by
    rw [GreensCDRP.heat, indicator_of_mem (mem_Ioi.mpr ht), mul_one, mul_pow,
      ← Real.exp_nat_mul]
    rw [show Real.exp (c * x) * ((Real.sqrt (2 * Real.pi * t))⁻¹ ^ M *
        Real.exp ((M : ℝ) * (-(y - x) ^ 2 / (2 * t)))) =
      (Real.sqrt (2 * Real.pi * t))⁻¹ ^ M *
        Real.exp (c * x + (M : ℝ) * (-(y - x) ^ 2 / (2 * t))) by rw [Real.exp_add]; ring]
    rw [he, Real.exp_sub, hcoef, gaussianPDFReal]
    simp only [NNReal.coe_one, sub_zero, mul_one]
    rw [neg_div, Real.exp_neg]
    field_simp
    rw [← mul_pow, one_div_mul_cancel (by positivity), one_pow]
  have hcancel : D * d * Real.exp E * d⁻¹ = D * Real.exp E := by field_simp
  refine ⟨?_, ?_, ?_⟩
  · simpa only [hfun] using hh.1.const_mul (D * d * Real.exp E)
  · simp only [hfun, integral_const_mul, hh.2.1, ← mul_assoc, hcancel, hdb]
    rfl
  · simp only [hfun, integral_const_mul, hh.2.2, ← mul_assoc, hcancel, hdb]
    rfl

/-- H `int1c` and `int2c`, KH-E44: both signed exponential Poisson half-line
integrals converge to their heat-kernel counterparts. -/
theorem tilted_pN_halfline_tendsto (t y c : ℝ) (ht : 0 < t) (M : ℕ) (hM : 1 ≤ M) :
    Integrable (fun x : ℝ => Real.exp (c * x) * GreensCDRP.heat t (y - x) ^ M) ∧
      (∀ᶠ N : ℕ+ in atTop, 0 < (M : ℝ) + c / Real.sqrt (N : ℝ) ∧
        Integrable (fun x : ℝ => Real.exp (c * x) * pN N t y 0 x ^ M)) ∧
      Tendsto (fun N : ℕ+ => ∫ x in Ioi (0 : ℝ), Real.exp (c * x) * pN N t y 0 x ^ M)
        atTop (𝓝 (∫ x in Ioi (0 : ℝ), Real.exp (c * x) * GreensCDRP.heat t (y - x) ^ M)) ∧
      Tendsto (fun N : ℕ+ => ∫ x in Iic (0 : ℝ), Real.exp (c * x) * pN N t y 0 x ^ M)
        atTop (𝓝 (∫ x in Iic (0 : ℝ), Real.exp (c * x) * GreensCDRP.heat t (y - x) ^ M)) := by
  let n : ℕ+ → ℕ := fun N => (⌊t * (N : ℝ)⌋ : ℤ).toNat
  let r : ℕ+ → ℝ := fun N => (M : ℝ) + c / Real.sqrt (N : ℝ)
  let A : ℕ+ → ℝ := fun N => Real.sqrt (N : ℝ) ^ (M - 1) *
    Real.exp (c * (y + t * Real.sqrt (N : ℝ))) * ((M * n N).factorial : ℝ) /
      ((n N).factorial ^ M * r N ^ (M * n N + 1))
  let F : ℕ+ → ℝ := fun N => cdf (gammaMeasure (((M * n N : ℕ) : ℝ) + 1) 1)
    (r N * (t * (N : ℝ) + Real.sqrt (N : ℝ) * y))
  have hMR : 0 < (M : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hM)
  have hN : Tendsto (fun N : ℕ+ => (N : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp tendsto_PNat_val_atTop_atTop
  have hSi : Tendsto (fun N : ℕ+ => (Real.sqrt (N : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hN)
  have hr : Tendsto r atTop (𝓝 (M : ℝ)) := by
    simpa only [r, div_eq_mul_inv, mul_zero, add_zero] using (hSi.const_mul c).const_add (M : ℝ)
  have hpos : ∀ᶠ N in atTop, 0 < r N := hr.eventually_const_lt hMR
  have hkernel (N : ℕ+) (x : ℝ) : pN N t y 0 x = Real.sqrt (N : ℝ) *
      PathLaws.Poisson.q (n N : ℤ) (Real.sqrt (N : ℝ) * (y + t * Real.sqrt (N : ℝ) - x)) := by
    have hf : 0 ≤ (⌊t * (N : ℝ)⌋ : ℤ) := Int.floor_nonneg.mpr (by positivity)
    have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ N by positivity)
    simp only [pN, zero_mul, Int.floor_zero, sub_zero, n, Int.toNat_of_nonneg hf]
    congr 2
    nlinarith only [congrArg (fun z : ℝ => t * z) hsq]
  have hform : ∀ᶠ N in atTop, Integrable (fun x : ℝ => Real.exp (c * x) * pN N t y 0 x ^ M) ∧
      (∫ x in Ioi (0 : ℝ), Real.exp (c * x) * pN N t y 0 x ^ M) = A N * F N ∧
      (∫ x in Iic (0 : ℝ), Real.exp (c * x) * pN N t y 0 x ^ M) = A N * (1 - F N) := by
    filter_upwards [hpos] with N hrN
    have hh := tilted_q_halfline (n N) M hM (Real.sqrt (N : ℝ))
      (y + t * Real.sqrt (N : ℝ)) c (by positivity) hrN
    have harg : r N * Real.sqrt (N : ℝ) * (y + t * Real.sqrt (N : ℝ)) =
        r N * (t * (N : ℝ) + Real.sqrt (N : ℝ) * y) := by
      rw [mul_assoc]
      congr 1
      nlinarith only [congrArg (fun z : ℝ => t * z)
        (Real.sq_sqrt (show (0 : ℝ) ≤ N by positivity))]
    simpa only [hkernel, A, F, r, harg] using hh
  have hheat := tilted_heat_halfline t y c ht M hM
  have hA := tilted_prefactor_tendsto t y c ht M hM
  have hF := tilted_gamma_cdf_tendsto t y c ht M hM
  change Tendsto A atTop _ at hA
  change Tendsto F atTop _ at hF
  refine ⟨hheat.1, ?_, ?_, ?_⟩
  · filter_upwards [hpos, hform] with N hp hh
    exact ⟨hp, hh.1⟩
  · have hp := hA.mul hF
    rw [← hheat.2.1] at hp
    exact hp.congr' (hform.mono fun _ hh => hh.2.1.symm)
  · have hp := hA.mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hF)
    rw [← hheat.2.2] at hp
    exact hp.congr' (hform.mono fun _ hh => hh.2.2.symm)

private lemma exp_abs_split (α : ℝ) (f : ℝ → ℝ)
    (hp : Integrable (fun x => Real.exp (α * x) * f x))
    (hm : Integrable (fun x => Real.exp ((-α) * x) * f x)) :
    Integrable (fun x => Real.exp (α * |x|) * f x) ∧
      (∫ x : ℝ, Real.exp (α * |x|) * f x) =
        (∫ x in Ioi (0 : ℝ), Real.exp (α * x) * f x) +
          ∫ x in Iic (0 : ℝ), Real.exp ((-α) * x) * f x := by
  have he (x : ℝ) : Real.exp (α * |x|) * f x =
      (Ioi (0 : ℝ)).indicator (fun x => Real.exp (α * x) * f x) x +
        (Iic (0 : ℝ)).indicator (fun x => Real.exp ((-α) * x) * f x) x := by
    by_cases hx : 0 < x
    · rw [abs_of_pos hx, indicator_of_mem (mem_Ioi.mpr hx),
        indicator_of_notMem (show x ∉ Iic (0 : ℝ) from not_le_of_gt hx), add_zero]
    · rw [abs_of_nonpos (le_of_not_gt hx),
        indicator_of_notMem (show x ∉ Ioi (0 : ℝ) from hx),
        indicator_of_mem (mem_Iic.mpr (le_of_not_gt hx)), zero_add]
      congr 2
      ring
  have hi := (hp.indicator (s := Ioi (0 : ℝ)) measurableSet_Ioi).add
    (hm.indicator (s := Iic (0 : ℝ)) measurableSet_Iic)
  refine ⟨?_, ?_⟩
  · simp only [he]
    convert! hi using 1
  · simp only [he, integral_add (hp.indicator measurableSet_Ioi) (hm.indicator measurableSet_Iic),
      integral_indicator measurableSet_Ioi, integral_indicator measurableSet_Iic]

/-- H `lem:moment_bd (ii)`, `itm:intconv`, KH-E44: the weighted Poisson power
mass converges, with eventual integrability under the positive negative-tail rate. -/
theorem integral_exp_abs_mul_pN_pow_tendsto_impl (t y α : ℝ) (ht : 0 < t)
    (hα : 0 < α) (M : ℕ) (hM : 1 ≤ M) :
    Integrable (fun x : ℝ => Real.exp (α * |x|) * GreensCDRP.heat t (y - x) ^ M) ∧
      (∀ᶠ N : ℕ+ in atTop,
        0 < (M : ℝ) - α / Real.sqrt (N : ℝ) ∧
          IntegrableOn (fun x : ℝ => Real.exp (α * |x|) * pN N t y 0 x ^ M)
            (Iic (t * Real.sqrt (N : ℝ) + y))) ∧
      Tendsto (fun N : ℕ+ => ∫ x in Iic (t * Real.sqrt (N : ℝ) + y),
        Real.exp (α * |x|) * pN N t y 0 x ^ M) atTop
        (𝓝 (∫ x : ℝ, Real.exp (α * |x|) * GreensCDRP.heat t (y - x) ^ M)) := by
  -- Use the two signed tilts on their respective half-lines.
  have hp := tilted_pN_halfline_tendsto t y α ht M hM
  have hm := tilted_pN_halfline_tendsto t y (-α) ht M hM
  have hheat := exp_abs_split α (fun x => GreensCDRP.heat t (y - x) ^ M) hp.1 hm.1
  have hMR : 0 < (M : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hM)
  have hN : Tendsto (fun N : ℕ+ => (N : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp tendsto_PNat_val_atTop_atTop
  have hrate : ∀ᶠ N : ℕ+ in atTop, 0 < (M : ℝ) - α / Real.sqrt (N : ℝ) := by
    filter_upwards [hN.eventually (eventually_gt_atTop ((α / M) ^ 2))] with N h
    have hroot := Real.sqrt_lt_sqrt (sq_nonneg (α / M)) h
    rw [Real.sqrt_sq (div_nonneg hα.le hMR.le)] at hroot
    apply sub_pos.mpr
    apply (div_lt_iff₀ (by positivity : 0 < Real.sqrt (N : ℝ))).2
    exact ((div_lt_iff₀ hMR).1 hroot).trans_eq (mul_comm _ _)
  have hsupport (N : ℕ+)
      (hi : Integrable (fun x : ℝ => Real.exp (α * |x|) * pN N t y 0 x ^ M)) :
      (∫ x in Iic (t * Real.sqrt (N : ℝ) + y),
      Real.exp (α * |x|) * pN N t y 0 x ^ M) =
        ∫ x : ℝ, Real.exp (α * |x|) * pN N t y 0 x ^ M := by
    have hsplit := integral_add_compl (s := Iic (t * Real.sqrt (N : ℝ) + y)) measurableSet_Iic hi
    have hz : (∫ x in (Iic (t * Real.sqrt (N : ℝ) + y))ᶜ,
        Real.exp (α * |x|) * pN N t y 0 x ^ M) = 0 := by
      apply integral_eq_zero_of_ae
      refine ae_restrict_of_forall_mem (measurableSet_Iic.compl) fun x hx => ?_
      have hx' : t * Real.sqrt (N : ℝ) + y < x := lt_of_not_ge hx
      have hL : t * (N : ℝ) + Real.sqrt (N : ℝ) * (y - x) < 0 := by
        have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ N by positivity)
        have hneg := mul_neg_of_pos_of_neg (by positivity : 0 < Real.sqrt (N : ℝ))
          (sub_neg.mpr hx')
        nlinarith only [hneg, congrArg (fun z : ℝ => t * z) hsq]
      have hq : PathLaws.Poisson.q (⌊t * (N : ℝ)⌋ - ⌊0 * (N : ℝ)⌋)
          ((t - 0) * (N : ℝ) + Real.sqrt (N : ℝ) * (y - x)) = 0 := by
        rw [PathLaws.Poisson.q, dite_eq_right (by
          intro hh; exact (not_le_of_gt hL) (by simpa only [sub_zero] using hh.2))]
      simp only [pN, hq, mul_zero, zero_pow (by omega : M ≠ 0), Pi.zero_apply]
    simpa only [hz, add_zero] using hsplit
  refine ⟨hheat.1, ?_, ?_⟩
  · filter_upwards [hrate, hp.2.1, hm.2.1] with N hr hplus hminus
    exact ⟨hr, (exp_abs_split α (fun x => pN N t y 0 x ^ M) hplus.2 hminus.2).1.integrableOn⟩
  · have hlim := hp.2.2.1.add hm.2.2.2
    rw [← hheat.2] at hlim
    apply hlim.congr'
    filter_upwards [hp.2.1, hm.2.1] with N hplus hminus
    have hsplit := exp_abs_split α (fun x => pN N t y 0 x ^ M) hplus.2 hminus.2
    rw [hsupport N hsplit.1, hsplit.2]

end KPZHorizon.PoissonWeighted

end
