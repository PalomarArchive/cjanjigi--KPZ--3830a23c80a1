module

public import Mathlib.Probability.Moments.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Probability.Process.Adapted

@[expose] public section

/-!
# Conditional exponential moment estimates

Auxiliary estimates for the conditional Bernstein argument in
`ConditionalBernstein`: the exponential remainder, the local conditional MGF,
and the integrable tower step.
-/

open MeasureTheory ProbabilityTheory Filter Real
open scoped BigOperators

namespace PathLaws

private lemma exp_le_quadratic_remainder (x : ℝ) :
    exp x ≤ 1 + x + x ^ 2 * exp |x| := by
  have h := Complex.norm_exp_sub_sum_le_norm_mul_exp (x : ℂ) 2
  have hreal : |exp x - (1 + x)| ≤ |x| ^ 2 * exp |x| := by
    have h' : ‖Complex.exp (x : ℂ) - (1 + (x : ℂ))‖ ≤ x ^ 2 * exp |x| := by
      simpa [Finset.sum_range_succ] using h
    rw [← Complex.ofReal_exp] at h'
    norm_cast at h'
    simpa only [Real.norm_eq_abs, sq_abs] using h'
  have := (le_abs_self (exp x - (1 + x))).trans hreal
  rw [sq_abs] at this
  linarith only [this]

private lemma sq_mul_exp_le (a t x : ℝ) (ha : 0 < a) (ht : |t| ≤ a / 2) :
    x ^ 2 * exp |t * x| ≤ (8 / a ^ 2) * exp (a * |x|) := by
  have hpow := Real.pow_div_factorial_le_exp (a * |x| / 2)
    (by positivity : 0 ≤ a * |x| / 2) 2
  norm_num only [Nat.factorial, Nat.cast_ofNat, Nat.cast_one, mul_one] at hpow
  have hsq : x ^ 2 ≤ (8 / a ^ 2) * exp (a * |x| / 2) := by
    have habs : |x| ^ 2 = x ^ 2 := sq_abs x
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ (sq_pos_of_pos ha)).mpr
    nlinarith only [hpow, habs, sq_nonneg a]
  have hexp : exp |t * x| ≤ exp (a * |x| / 2) := by
    rw [abs_mul]
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_le_mul_of_nonneg_right ht (abs_nonneg x)]
  calc
    x ^ 2 * exp |t * x| ≤ ((8 / a ^ 2) * exp (a * |x| / 2)) *
        exp (a * |x| / 2) := mul_le_mul hsq hexp (exp_nonneg _) (by positivity)
    _ = (8 / a ^ 2) * exp (a * |x|) := by
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring

/-- Conditional Bernstein, local MGF step: a centered integrable variable with
an integrable exponential absolute moment has a quadratic conditional MGF bound
for parameters of absolute value at most half the exponential moment parameter. -/
theorem condExp_exp_mul_le_of_exp_abs {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {m : MeasurableSpace Ω}
    (hm : m ≤ mΩ) {X : Ω → ℝ} {a K t : ℝ} (ha : 0 < a)
    (hX : Integrable X μ) (he : Integrable (fun ω ↦ exp (a * |X ω|)) μ)
    (hzero : μ[X | m] =ᵐ[μ] 0)
    (hbound : ∀ᵐ ω ∂μ, μ[fun ω ↦ exp (a * |X ω|) | m] ω ≤ K)
    (ht : |t| ≤ a / 2) :
    Integrable (fun ω ↦ exp (t * X ω)) μ ∧
      ∀ᵐ ω ∂μ, μ[fun ω ↦ exp (t * X ω) | m] ω ≤
        exp ((8 * max K 1 / a ^ 2) * t ^ 2) := by
  -- Domination by the given exponential moment also supplies integrability.
  have ht' : |t| ≤ a := ht.trans (by linarith only [ha])
  have hint : Integrable (fun ω ↦ exp (t * X ω)) μ := by
    apply he.mono' ((hX.aemeasurable.const_mul t).exp.aestronglyMeasurable)
    filter_upwards with ω
    rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
    apply Real.exp_le_exp.mpr
    exact (le_abs_self (t * X ω)).trans (by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right ht' (abs_nonneg _))
  refine ⟨hint, ?_⟩
  -- Apply the exponential remainder and absorb its polynomial factor.
  let b : ℝ := (8 / a ^ 2) * t ^ 2
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hrem : ∀ ω, exp (t * X ω) ≤ 1 + t * X ω + b * exp (a * |X ω|) := by
    intro ω
    calc
      exp (t * X ω) ≤ 1 + t * X ω + (t * X ω) ^ 2 * exp |t * X ω| :=
        exp_le_quadratic_remainder _
      _ ≤ 1 + t * X ω + b * exp (a * |X ω|) := by
        have := mul_le_mul_of_nonneg_left (sq_mul_exp_le a t (X ω) ha ht) (sq_nonneg t)
        dsimp [b]
        nlinarith only [this]
  have hi := ((integrable_const 1).add (hX.const_mul t)).add (he.const_mul b)
  have hmono := condExp_mono (m := m) hint hi (ae_of_all _ hrem)
  have hadd := condExp_add ((integrable_const 1).add (hX.const_mul t)) (he.const_mul b) m
  have hadd' := condExp_add (integrable_const (1 : ℝ)) (hX.const_mul t) m
  have hmul := condExp_smul t X m (μ := μ)
  have hmul' := condExp_smul b (fun ω ↦ exp (a * |X ω|)) m (μ := μ)
  change μ[fun ω ↦ t * X ω | m] =ᵐ[μ] fun ω ↦ t * μ[X | m] ω at hmul
  change μ[fun ω ↦ b * exp (a * |X ω|) | m] =ᵐ[μ]
    (fun ω ↦ b * μ[fun ω ↦ exp (a * |X ω|) | m] ω) at hmul'
  filter_upwards [hmono, hadd, hadd', hmul, hmul', hzero, hbound]
    with ω hmono hadd hadd' hmul hmul' hzero hbound
  simp only [Pi.add_apply] at hadd hadd'
  rw [hzero, Pi.zero_apply, mul_zero] at hmul
  calc
    μ[fun ω ↦ exp (t * X ω) | m] ω ≤ 1 + b * K := by
      rw [hadd, hadd', condExp_const hm, hmul, hmul', add_zero] at hmono
      exact hmono.trans (by gcongr)
    _ ≤ 1 + (8 * max K 1 / a ^ 2) * t ^ 2 := by
      calc
        1 + b * K ≤ 1 + b * max K 1 := by gcongr; exact le_max_left K 1
        _ = 1 + (8 * max K 1 / a ^ 2) * t ^ 2 := by dsimp [b]; ring
    _ ≤ exp ((8 * max K 1 / a ^ 2) * t ^ 2) := by
      simpa only [add_comm] using Real.add_one_le_exp ((8 * max K 1 / a ^ 2) * t ^ 2)

/-- Conditional Bernstein, tower step: a bounded conditional expectation of a
nonnegative integrable factor makes its product with a nonnegative integrable
measurable factor integrable, and bounds the integral of that product. -/
theorem integrable_mul_and_integral_le_of_condExp_le {Ω : Type*}
    {m mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    (hm : m ≤ mΩ) {f g : Ω → ℝ} {B : ℝ}
    (hf : Measurable[m] f) (hfi : Integrable f μ) (hg : Integrable g μ)
    (hf0 : ∀ ω, 0 ≤ f ω) (hg0 : ∀ ω, 0 ≤ g ω) (hB : 0 ≤ B)
    (hbound : ∀ᵐ ω ∂μ, μ[g | m] ω ≤ B) :
    Integrable (fun ω ↦ f ω * g ω) μ ∧
      (∫ ω, f ω * g ω ∂μ) ≤ B * ∫ ω, f ω ∂μ := by
  classical
  -- First pull out bounded restrictions of the measurable factor.
  let s : ℕ → Set Ω := fun n ↦ {ω | f ω ≤ (n : ℝ)}
  have hs (n : ℕ) : MeasurableSet[m] (s n) := hf measurableSet_Iic
  have hsm (n : ℕ) : MeasurableSet (s n) := hm _ (hs n)
  have htrunc (n : ℕ) :
      Integrable (fun ω ↦ (s n).indicator f ω * g ω) μ ∧
      (∫ ω, (s n).indicator f ω * g ω ∂μ) ≤ B * ∫ ω, f ω ∂μ := by
    have hfn : Measurable[m] ((s n).indicator f) := hf.indicator (hs n)
    have hfn0 (ω : Ω) : 0 ≤ (s n).indicator f ω := by
      exact Set.indicator_nonneg (fun ω _ ↦ hf0 ω) ω
    have hfnle (ω : Ω) : (s n).indicator f ω ≤ f ω := by
      exact Set.indicator_le_self' (fun ω _ ↦ hf0 ω) ω
    have hnorm : ∀ᵐ ω ∂μ, ‖(s n).indicator f ω‖ ≤ (n : ℝ) := by
      filter_upwards with ω
      rw [Real.norm_of_nonneg (hfn0 ω)]
      by_cases hω : ω ∈ s n
      · rw [Set.indicator_of_mem hω]; exact hω
      · rw [Set.indicator_of_notMem hω]; positivity
    have hprod := hg.bdd_mul (hfn.mono hm le_rfl).aestronglyMeasurable hnorm
    have hpull := condExp_mul_of_stronglyMeasurable_left hfn.stronglyMeasurable hprod hg
    have hprodB : Integrable (fun ω ↦ (s n).indicator f ω * B) μ :=
      (hfi.indicator (hsm n)).mul_const B
    have hle : (∫ ω, (s n).indicator f ω * g ω ∂μ) ≤
        ∫ ω, (s n).indicator f ω * B ∂μ := by
      calc
        _ = ∫ ω, (s n).indicator f ω * μ[g | m] ω ∂μ := by
          rw [← integral_condExp hm (f := fun ω ↦ (s n).indicator f ω * g ω)]
          exact integral_congr_ae hpull
        _ ≤ _ := integral_mono_ae (integrable_condExp.congr hpull) hprodB (by
          filter_upwards [hbound] with ω hω
          exact mul_le_mul_of_nonneg_left hω (hfn0 ω))
    refine ⟨hprod, hle.trans ?_⟩
    rw [integral_mul_const, mul_comm]
    exact mul_le_mul_of_nonneg_left
      (integral_mono (hfi.indicator (hsm n)) hfi hfnle) hB
  -- The restrictions exhaust the space and have uniformly bounded integrals.
  have hcover : AECover μ atTop s := by
    refine ⟨?_, hsm⟩
    filter_upwards with ω
    exact tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (f ω))
  have hlocal (n : ℕ) : IntegrableOn (fun ω ↦ f ω * g ω) (s n) μ := by
    apply (integrable_indicator_iff (hsm n)).mp
    change Integrable (fun ω ↦ (s n).indicator (fun ω ↦ f ω * g ω) ω) μ
    simpa only [Set.indicator_mul_left] using (htrunc n).1
  have hprod : Integrable (fun ω ↦ f ω * g ω) μ := by
    apply hcover.integrable_of_integral_bounded_of_nonneg_ae
      (B * ∫ ω, f ω ∂μ) hlocal (ae_of_all _ fun ω ↦ mul_nonneg (hf0 ω) (hg0 ω))
    filter_upwards with n
    rw [← integral_indicator (hsm n)]
    simpa only [Set.indicator_mul_left] using (htrunc n).2
  -- Now the ordinary integrable pull-out identity applies to the full product.
  have hpull := condExp_mul_of_stronglyMeasurable_left hf.stronglyMeasurable hprod hg
  refine ⟨hprod, ?_⟩
  calc
    _ = ∫ ω, f ω * μ[g | m] ω ∂μ := by
      rw [← integral_condExp hm (f := fun ω ↦ f ω * g ω)]
      exact integral_congr_ae hpull
    _ ≤ ∫ ω, B * f ω ∂μ := integral_mono_ae (integrable_condExp.congr hpull)
      (hfi.const_mul B) (by
        filter_upwards [hbound] with ω hω
        simpa only [mul_comm B] using mul_le_mul_of_nonneg_left hω (hf0 ω))
    _ = _ := integral_const_mul B f

end PathLaws
