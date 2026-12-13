module

public import Mathlib.Analysis.PSeries
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Weighted coordinates

The reciprocal Hermite weights in `sec:WNsetting` are summable. Marginal
unit second moments then give almost sure weighted square summability by
Tonelli. This is the coordinate estimate used to construct the Gaussian law
underlying `prop:mixing`; independence is unnecessary for this estimate.
-/

@[expose] public section

namespace HermiteSobolev

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal

/-- The reciprocal fourth-order Hermite weights of `sec:WNsetting` are summable. -/
theorem summable_reciprocal_hermite_weights :
    Summable (fun i : ℕ × ℕ =>
      (16 * (1 + (i.1 : ℝ) + (i.2 : ℝ)) ^ 4)⁻¹) := by
  -- Compare with a product of two convergent second-power series.
  let p (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1) ^ 2
  have hp : Summable p := by
    have h := Real.summable_one_div_nat_pow.mpr (by decide : 1 < (2 : ℕ))
    simpa only [p, Function.comp_def, Nat.cast_succ] using h.comp_injective Nat.succ_injective
  have hp_nonneg (n : ℕ) : 0 ≤ p n := by
    dsimp [p]
    positivity
  have hprod : Summable (fun i : ℕ × ℕ => p i.1 * p i.2) :=
    hp.mul_of_nonneg hp hp_nonneg hp_nonneg
  refine Summable.of_nonneg_of_le (fun _ => by positivity) ?_ hprod
  rintro ⟨m, n⟩
  have hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hden : ((m : ℝ) + 1) * ((n : ℝ) + 1) ≤
      4 * (1 + (m : ℝ) + (n : ℝ)) ^ 2 := by
    nlinarith only [hm, hn, mul_nonneg hm hn, sq_nonneg (m : ℝ), sq_nonneg (n : ℝ)]
  have hsq := pow_le_pow_left₀ (by positivity) hden 2
  have hfour : (4 * (1 + (m : ℝ) + (n : ℝ)) ^ 2) ^ 2 =
      16 * (1 + (m : ℝ) + (n : ℝ)) ^ 4 := by ring
  rw [hfour] at hsq
  dsimp [p]
  rw [one_div_mul_one_div, ← mul_pow]
  simpa only [one_div] using one_div_le_one_div_of_le (by positivity) hsq

/-- Marginal unit second moments and square-summable weights give the almost
sure coordinate estimate used in `sec:WNsetting`, without independence. -/
theorem ae_summable_weighted_sq
    {I Ω : Type*} [Countable I] [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : I → Ω → ℝ) (w : I → ℝ)
    (hX : ∀ i, Measurable (X i))
    (hsecond : ∀ i,
      Integrable (fun ω => X i ω ^ 2) P ∧
      (∫ ω, X i ω ^ 2 ∂P) = 1)
    (hw : Summable (fun i => w i ^ 2)) :
    ∀ᵐ ω ∂P, Summable (fun i => (w i * X i ω) ^ 2) := by
  let f (i : I) (ω : Ω) : ℝ≥0∞ := ENNReal.ofReal ((w i * X i ω) ^ 2)
  have hf (i : I) : Measurable (f i) := by
    dsimp [f]
    exact ((measurable_const.mul (hX i)).pow_const 2).ennreal_ofReal
  -- Each weighted second moment is exactly the squared weight.
  have hcoord (i : I) : (∫⁻ ω, ENNReal.ofReal (X i ω ^ 2) ∂P) = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hsecond i).1
      (Eventually.of_forall fun ω => sq_nonneg (X i ω)), (hsecond i).2,
      ENNReal.ofReal_one]
  have hintegral (i : I) : (∫⁻ ω, f i ω ∂P) = ENNReal.ofReal (w i ^ 2) := by
    simp only [f, mul_pow, ENNReal.ofReal_mul (sq_nonneg (w i))]
    rw [lintegral_const_mul _ ((hX i).pow_const 2).ennreal_ofReal, hcoord i, mul_one]
  -- Tonelli makes the integral of the nonnegative sum finite.
  have hfinite : (∫⁻ ω, ∑' i, f i ω ∂P) ≠ ∞ := by
    rw [lintegral_tsum (fun i => (hf i).aemeasurable)]
    simp only [hintegral]
    exact hw.tsum_ofReal_ne_top
  -- Finite integral implies finiteness almost everywhere, hence real summability.
  have hae := ae_lt_top' (AEMeasurable.tsum (fun i => (hf i).aemeasurable)) hfinite
  filter_upwards [hae] with ω hω
  have hs := ENNReal.summable_toReal hω.ne
  simpa only [f, ENNReal.toReal_ofReal (sq_nonneg _)] using hs

end HermiteSobolev
