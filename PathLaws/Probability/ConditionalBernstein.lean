module

public import PathLaws.Probability.ConditionalBernsteinAux

@[expose] public section

/-!
# Bernstein's inequality from conditional exponential moments

The increments are indexed from zero: `D i` is measurable at time `i + 1`
and is centered conditionally on time `i`. Exponential absolute moments are
assumed integrable, with a uniform almost sure conditional bound. The local
MGF estimate is iterated by the tower property and used in Chernoff's bound.
No independence or regular conditional distribution is required.
-/

open MeasureTheory ProbabilityTheory Filter Real
open scoped BigOperators

namespace PathLaws

/-- Conditional Bernstein, iterated MGF step: the MGF of the first `n`
martingale differences is bounded by `exp (C * n * t²)` for `|t| ≤ a / 2`,
where `C = 8 * max K 1 / a²`. The exponential of the sum is integrable. -/
theorem integrable_exp_sum_and_mgf_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {D : ℕ → Ω → ℝ} {a K t : ℝ} (ha : 0 < a) (ht : |t| ≤ a / 2)
    (n : ℕ)
    (hadapt : ∀ i < n, Measurable[ℱ (i + 1)] (D i))
    (hD : ∀ i < n, Integrable (D i) μ)
    (he : ∀ i < n, Integrable (fun ω ↦ exp (a * |D i ω|)) μ)
    (hzero : ∀ i < n, μ[D i | ℱ i] =ᵐ[μ] 0)
    (hbound : ∀ i < n, ∀ᵐ ω ∂μ,
      μ[fun ω ↦ exp (a * |D i ω|) | ℱ i] ω ≤ K) :
    Integrable (fun ω ↦ exp (t * ∑ i ∈ Finset.range n, D i ω)) μ ∧
      mgf (fun ω ↦ ∑ i ∈ Finset.range n, D i ω) μ t ≤
        exp ((8 * max K 1 / a ^ 2) * n * t ^ 2) := by
  induction n with
  | zero => simp [mgf]
  | succ n ih =>
    -- The previous partial sum is measurable at the conditioning time.
    have hprev := ih (fun i hi ↦ hadapt i (Nat.lt_succ_of_lt hi))
      (fun i hi ↦ hD i (Nat.lt_succ_of_lt hi))
      (fun i hi ↦ he i (Nat.lt_succ_of_lt hi))
      (fun i hi ↦ hzero i (Nat.lt_succ_of_lt hi))
      (fun i hi ↦ hbound i (Nat.lt_succ_of_lt hi))
    have hmeas : Measurable[ℱ n] (fun ω ↦ exp (t * ∑ i ∈ Finset.range n, D i ω)) := by
      apply Measurable.exp
      apply Measurable.const_mul
      apply Finset.measurable_fun_sum
      intro i hi
      have hi' : i < n := Finset.mem_range.mp hi
      exact (hadapt i (Nat.lt_succ_of_lt hi')).mono (ℱ.mono hi') le_rfl
    -- The local conditional MGF bound is the input to the tower step.
    have hlocal := condExp_exp_mul_le_of_exp_abs (ℱ.le n) ha
      (hD n (Nat.lt_succ_self n)) (he n (Nat.lt_succ_self n))
      (hzero n (Nat.lt_succ_self n)) (hbound n (Nat.lt_succ_self n)) ht
    have hstep := integrable_mul_and_integral_le_of_condExp_le (ℱ.le n)
      hmeas hprev.1 hlocal.1 (fun _ ↦ exp_nonneg _) (fun _ ↦ exp_nonneg _)
      (exp_nonneg _) hlocal.2
    have hidentity : (fun ω ↦ exp (t * ∑ i ∈ Finset.range (n + 1), D i ω)) =
        (fun ω ↦ exp (t * ∑ i ∈ Finset.range n, D i ω) * exp (t * D n ω)) := by
      funext ω
      rw [Finset.sum_range_succ, mul_add, Real.exp_add]
    refine ⟨hidentity ▸ hstep.1, ?_⟩
    -- Multiply the previous bound and combine the two exponential factors.
    change (∫ ω, exp (t * ∑ i ∈ Finset.range (n + 1), D i ω) ∂μ) ≤ _
    rw [hidentity]
    calc
      _ ≤ exp ((8 * max K 1 / a ^ 2) * t ^ 2) *
          mgf (fun ω ↦ ∑ i ∈ Finset.range n, D i ω) μ t := hstep.2
      _ ≤ exp ((8 * max K 1 / a ^ 2) * t ^ 2) *
          exp ((8 * max K 1 / a ^ 2) * n * t ^ 2) :=
        mul_le_mul_of_nonneg_left hprev.2 (exp_nonneg _)
      _ = _ := by rw [← Real.exp_add, Nat.cast_add, Nat.cast_one]; congr 1; ring

private lemma chernoff_local_quadratic {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ} {C r N u : ℝ}
    (hC : 0 < C) (hr : 0 < r) (hN : 0 < N) (hu : 0 ≤ u)
    (hmgf : ∀ t : ℝ, |t| ≤ r →
      Integrable (fun ω ↦ exp (t * X ω)) μ ∧ mgf X μ t ≤ exp (C * N * t ^ 2)) :
    μ.real {ω | u ≤ X ω} ≤
      exp (-(min (1 / (4 * C)) (r / 2)) * min (u ^ 2 / N) u) := by
  -- Choose the quadratic optimizer, capped at the radius of the MGF interval.
  let t : ℝ := min (u / (2 * C * N)) r
  have ht0 : 0 ≤ t := le_min (by positivity) hr.le
  have htr : |t| ≤ r := by rw [abs_of_nonneg ht0]; exact min_le_right _ _
  have hbase := measure_ge_le_exp_mul_mgf u ht0 (hmgf t htr).1
  have htail : μ.real {ω | u ≤ X ω} ≤ exp (-t * u + C * N * t ^ 2) := by
    calc
      _ ≤ exp (-t * u) * mgf X μ t := hbase
      _ ≤ exp (-t * u) * exp (C * N * t ^ 2) :=
        mul_le_mul_of_nonneg_left (hmgf t htr).2 (exp_nonneg _)
      _ = _ := (Real.exp_add _ _).symm
  apply htail.trans
  apply Real.exp_le_exp.mpr
  have hm0 : 0 ≤ min (u ^ 2 / N) u := le_min (by positivity) hu
  have hcm : min (1 / (4 * C)) (r / 2) * min (u ^ 2 / N) u ≤
      (1 / (4 * C)) * (u ^ 2 / N) :=
    mul_le_mul (min_le_left _ _) (min_le_left _ _) hm0 (by positivity)
  have hcr : min (1 / (4 * C)) (r / 2) * min (u ^ 2 / N) u ≤ r / 2 * u :=
    mul_le_mul (min_le_right _ _) (min_le_right _ _) hm0 (by positivity)
  by_cases hsmall : u / (2 * C * N) ≤ r
  · have ht : t = u / (2 * C * N) := min_eq_left hsmall
    rw [ht]
    have heq : -(u / (2 * C * N)) * u + C * N * (u / (2 * C * N)) ^ 2 =
        -(1 / (4 * C) * (u ^ 2 / N)) := by field_simp; ring
    rw [heq]
    linarith only [hcm]
  · have ht : t = r := min_eq_right (le_of_not_ge hsmall)
    have hlarge : 2 * C * N * r ≤ u := by
      have := (le_div_iff₀ (by positivity : 0 < 2 * C * N)).mp (le_of_not_ge hsmall)
      nlinarith only [this]
    rw [ht]
    nlinarith only [hcr, mul_le_mul_of_nonneg_right hlarge hr.le]

/-- Conditional Bernstein inequality: for `n > 0` centered martingale
differences whose conditional exponential absolute moments at `a > 0` are at
most `K`, the two-sided tail is at most `2 * exp (-c * min (u² / n) u)`.
Here `c = min (a² / (32 * max K 1)) (a / 4)` depends only on `a` and `K`. -/
theorem measure_abs_sum_ge_le_of_condExp_exp_abs {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {D : ℕ → Ω → ℝ} {a K : ℝ} (ha : 0 < a) (n : ℕ) (hn : 0 < n)
    (hadapt : ∀ i < n, Measurable[ℱ (i + 1)] (D i))
    (hD : ∀ i < n, Integrable (D i) μ)
    (he : ∀ i < n, Integrable (fun ω ↦ exp (a * |D i ω|)) μ)
    (hzero : ∀ i < n, μ[D i | ℱ i] =ᵐ[μ] 0)
    (hbound : ∀ i < n, ∀ᵐ ω ∂μ,
      μ[fun ω ↦ exp (a * |D i ω|) | ℱ i] ω ≤ K)
    {u : ℝ} (hu : 0 ≤ u) :
    μ.real {ω | u ≤ |∑ i ∈ Finset.range n, D i ω|} ≤
      2 * exp (-(min (a ^ 2 / (32 * max K 1)) (a / 4)) * min (u ^ 2 / n) u) := by
  let C : ℝ := 8 * max K 1 / a ^ 2
  have hK : 0 < max K 1 := lt_of_lt_of_le zero_lt_one (le_max_right K 1)
  have hC : 0 < C := by dsimp [C]; positivity
  have hr : 0 < a / 2 := half_pos ha
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hmgf (t : ℝ) (ht : |t| ≤ a / 2) :=
    integrable_exp_sum_and_mgf_le ha ht n hadapt hD he hzero hbound
  -- Chernoff at positive parameters controls the upper tail.
  have hright := chernoff_local_quadratic hC hr hN hu hmgf
  -- Negative parameters give the same estimate for the lower tail.
  have hneg (t : ℝ) (ht : |t| ≤ a / 2) :
      Integrable (fun ω ↦ exp (t * -(∑ i ∈ Finset.range n, D i ω))) μ ∧
      mgf (fun ω ↦ -(∑ i ∈ Finset.range n, D i ω)) μ t ≤
        exp (C * n * t ^ 2) := by
    simpa only [abs_neg, neg_mul, mul_neg, neg_sq, mgf] using hmgf (-t) (by
      simpa only [abs_neg] using ht)
  have hleft := chernoff_local_quadratic hC hr hN hu hneg
  have hconstant : min (1 / (4 * C)) (a / 2 / 2) =
      min (a ^ 2 / (32 * max K 1)) (a / 4) := by
    congr 1
    · dsimp [C]
      field_simp
      ring
    · ring
  rw [hconstant] at hright hleft
  -- The absolute-value event is the union of its two one-sided tails.
  have hevent : {ω | u ≤ |∑ i ∈ Finset.range n, D i ω|} =
      {ω | u ≤ ∑ i ∈ Finset.range n, D i ω} ∪
        {ω | u ≤ -(∑ i ∈ Finset.range n, D i ω)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_union, le_abs]
  rw [hevent]
  exact (measureReal_union_le _ _).trans (by linarith only [hright, hleft])

/-- The exponent constant in the conditional Bernstein inequality is positive
for every positive exponential moment parameter and every finite real bound. -/
theorem conditional_bernstein_constant_pos {a K : ℝ} (ha : 0 < a) :
    0 < min (a ^ 2 / (32 * max K 1)) (a / 4) := by
  have hK : 0 < max K 1 := lt_of_lt_of_le zero_lt_one (le_max_right K 1)
  exact lt_min (by positivity) (by positivity)

end PathLaws
