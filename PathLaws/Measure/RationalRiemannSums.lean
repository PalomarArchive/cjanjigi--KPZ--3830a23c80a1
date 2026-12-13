module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.ContinuousMap.CompactlySupported
public import Mathlib.Analysis.SpecificLimits.Basic

/-! Uniform rational-mesh sums for compact tests. -/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology CompactlySupported

namespace PathLaws

/-- Uniform left sums converge for a continuous integrand, with interval integrability.
This is the mesh approximation used in `lm:density` and [BI-7.2]. -/
theorem uniform_left_sums_tendsto
    (g : ℝ → ℝ) (hg : Continuous g) (a b : ℝ) (hab : a < b) :
    IntervalIntegrable g volume a b ∧
      Tendsto
        (fun n : ℕ => (b - a) / (n + 1 : ℕ) *
          ∑ i ∈ Finset.range (n + 1),
            g (a + (b - a) / (n + 1 : ℕ) * i))
        atTop (𝓝 (∫ y in a..b, g y)) := by
  refine ⟨hg.intervalIntegrable a b, ?_⟩
  -- Uniform continuity controls the oscillation on every mesh cell.
  apply Metric.tendsto_atTop.2
  intro ε hε
  obtain ⟨δ, hδ, hosc⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_Icc (a := a) (b := b)).uniformContinuousOn_of_continuous hg.continuousOn)
    (ε / (2 * (b - a))) (by positivity)
  have hmesh : Tendsto (fun n : ℕ => (b - a) / (n + 1 : ℕ)) atTop (𝓝 0) := by
    simpa only [mul_one_div, mul_zero, Nat.cast_add, Nat.cast_one] using
      (tendsto_const_nhds.mul (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hmesh.eventually (gt_mem_nhds hδ))
  refine ⟨N, fun n hn => ?_⟩
  let d : ℝ := (b - a) / (n + 1 : ℕ)
  let x : ℕ → ℝ := fun i => a + d * i
  have hd : 0 < d := by dsimp [d]; positivity
  have hdn : d * (n + 1 : ℕ) = b - a := by
    dsimp [d]; exact div_mul_cancel₀ _ (by positivity)
  have hx0 : x 0 = a := by simp [x]
  have hxn : x (n + 1) = b := by dsimp [x]; linarith only [hdn]
  have hstep (i : ℕ) : x (i + 1) - x i = d := by dsimp [x]; push_cast; ring
  have hmono : Monotone x := by
    intro i j hij
    dsimp [x]
    exact add_le_add_right (mul_le_mul_of_nonneg_left (show (i : ℝ) ≤ (j : ℝ) from Nat.cast_le.mpr hij) hd.le) a
  have hmem (i : ℕ) (hi : i ≤ n + 1) : x i ∈ Icc a b := by
    constructor
    · rw [← hx0]; exact hmono (Nat.zero_le i)
    · rw [← hxn]; exact hmono hi
  -- Sum adjacent interval integrals, then subtract their constant left values.
  have hsum : ∑ i ∈ Finset.range (n + 1),
      (∫ t in x i..x (i + 1), g t) = ∫ t in a..b, g t := by
    simpa only [hx0, hxn] using intervalIntegral.sum_integral_adjacent_intervals
      (fun i (_ : i < n + 1) => hg.intervalIntegrable (x i) (x (i + 1)))
  have hcell (i : ℕ) (hi : i ∈ Finset.range (n + 1)) :
      ‖d * g (x i) - ∫ t in x i..x (i + 1), g t‖ ≤
        (ε / (2 * (b - a))) * d := by
    have hi' : i < n + 1 := Finset.mem_range.1 hi
    have heq : d * g (x i) - (∫ t in x i..x (i + 1), g t) =
        ∫ t in x i..x (i + 1), g (x i) - g t := by
      rw [intervalIntegral.integral_sub (intervalIntegrable_const)
        (hg.intervalIntegrable _ _), intervalIntegral.integral_const]
      simp only [smul_eq_mul, hstep]
    rw [heq]
    have hbound := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := x i) (b := x (i + 1)) (C := ε / (2 * (b - a)))
      (f := fun t => g (x i) - g t) ?_
    · simpa only [hstep, abs_of_pos hd] using hbound
    intro t ht
    rw [uIoc_of_le (hmono (Nat.le_succ i))] at ht
    have htmem : t ∈ Icc a b :=
      ⟨(hmem i (by omega)).1.trans ht.1.le,
        ht.2.trans (hmem (i + 1) (by omega)).2⟩
    have hdist : dist (x i) t < δ := by
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.2 ht.1.le)]
      have hdδ : d < δ := hN n hn
      linarith only [ht.2, hdδ, hstep i]
    exact le_of_lt (by simpa only [Real.dist_eq, Real.norm_eq_abs] using
      (hosc (x i) (hmem i (by omega)) t htmem hdist))
  -- The total error is at most interval length times the mesh oscillation.
  rw [dist_eq_norm]
  change ‖d * ∑ i ∈ Finset.range (n + 1), g (x i) - ∫ t in a..b, g t‖ < ε
  rw [← hsum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i ∈ Finset.range (n + 1),
        ‖d * g (x i) - ∫ t in x i..x (i + 1), g t‖ := norm_sum_le _ _
    _ ≤ ∑ _i ∈ Finset.range (n + 1), (ε / (2 * (b - a))) * d :=
      Finset.sum_le_sum hcell
    _ = ε / 2 := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      calc
        _ = (ε / (2 * (b - a))) * (d * (n + 1 : ℕ)) := by ring
        _ = ε / 2 := by rw [hdn]; field_simp [ne_of_gt (sub_pos.mpr hab)]
    _ < ε := by linarith

/-- The compact-test integral in `lm:density` is the limit of its rational mesh sums. -/
theorem rational_riemann_sums
    (f : C(ℝ, ℝ)) (ψ : C_c(ℝ, ℝ))
    (k : ℕ) (hk : 1 ≤ k) (hs : tsupport ψ ⊆ Icc (-(k : ℝ)) k) :
    Integrable (fun x => ψ x * f x) volume ∧
    Tendsto
      (fun n : ℕ =>
        (2 * (k : ℝ) / ((n + 1 : ℕ) : ℝ)) *
          ∑ i ∈ Finset.range (n + 1),
            let x := -(k : ℝ) +
              2 * (k : ℝ) * (i : ℝ) / ((n + 1 : ℕ) : ℝ)
            ψ x * f x)
      atTop (𝓝 (∫ x, ψ x * f x)) := by
  have hg : Continuous (fun x => ψ x * f x) := ψ.continuous.mul f.continuous
  have hc : HasCompactSupport (fun x => ψ x * f x) := ψ.hasCompactSupport.mul_right
  refine ⟨hg.integrable_of_hasCompactSupport hc, ?_⟩
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hfull : (∫ x in -(k : ℝ)..k, ψ x * f x) = ∫ x, ψ x * f x := by
    rw [intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc]
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have hxψ : ψ x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (hs h))
    rw [hxψ, zero_mul]
  have h := (uniform_left_sums_tendsto (fun x => ψ x * f x) hg (-(k : ℝ)) k
    (by linarith)).2
  rw [hfull] at h
  convert h using 1
  funext n
  congr 1
  · ring
  · apply Finset.sum_congr rfl
    intro i _
    have hx : -(k : ℝ) + 2 * (k : ℝ) * (i : ℝ) / ((n + 1 : ℕ) : ℝ) =
        -(k : ℝ) + ((k : ℝ) - -(k : ℝ)) / ((n + 1 : ℕ) : ℝ) * i := by ring
    rw [hx]

end PathLaws
