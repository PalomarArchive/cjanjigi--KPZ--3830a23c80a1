module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Algebra.Support
import Mathlib
import GreensCDRP.Analysis.WeightedSeries
import GreensCDRP.MeasureTheory.GaussianWeight

/-!
# Gaussian tails under vague convergence

Fatou bounds the limiting Gaussian integral. A slower Gaussian controls the tails, so compact-test
convergence extends to Gaussian tests (`prop:IC:musat`).
-/

public section

namespace GreensCDRP

open MeasureTheory Filter Topology
open scoped ENNReal

/-- Fatou's lemma for nonnegative continuous integrands with real integrals (`prop:IC:musat`). -/
theorem lintegral_ofReal_le_of_tendsto {μ : Measure ℝ} {g : ℕ → ℝ → ℝ} {G : ℝ → ℝ}
    (hg : ∀ n, Continuous (g n)) (h0 : ∀ n x, 0 ≤ g n x) (hint : ∀ n, Integrable (g n) μ)
    (hlim : ∀ x, Tendsto (fun n => g n x) atTop (𝓝 (G x))) {A : ℝ}
    (hA : ∀ n, ∫ x, g n x ∂μ ≤ A) :
    ∫⁻ x, ENNReal.ofReal (G x) ∂μ ≤ ENNReal.ofReal A := by
  calc
    ∫⁻ x, ENNReal.ofReal (G x) ∂μ =
        ∫⁻ x, liminf (fun n => ENNReal.ofReal (g n x)) atTop ∂μ := by
      congr 1
      funext x
      exact (ENNReal.tendsto_ofReal (hlim x)).liminf_eq.symm
    _ ≤ liminf (fun n => ∫⁻ x, ENNReal.ofReal (g n x) ∂μ) atTop :=
      lintegral_liminf_le (fun n => (hg n).measurable.ennreal_ofReal)
    _ ≤ ENNReal.ofReal A := by
      apply liminf_le_of_frequently_le'
      apply Filter.Eventually.frequently
      exact Filter.Eventually.of_forall fun n => by
        rw [← ofReal_integral_eq_lintegral_ofReal (hint n) (ae_of_all μ (h0 n))]
        exact ENNReal.ofReal_le_ofReal (hA n)

/-- Vague convergence and a uniform bound on `∫ exp (-b y²)` give convergence of
`∫ exp (-a y²)` for every `a > b` (`prop:IC:musat`). -/
theorem tendsto_integral_exp_of_vague {μ : ℕ → Measure ℝ} {ν : Measure ℝ} {a b : ℝ}
    (hba : b < a)
    (hvague : ∀ ψ : ℝ → ℝ, Continuous ψ → HasCompactSupport ψ →
      Tendsto (fun n => ∫ x, ψ x ∂μ n) atTop (𝓝 (∫ x, ψ x ∂ν)))
    (hint : ∀ n, Integrable (fun y => Real.exp (-(b * y ^ 2))) (μ n))
    (hintν : Integrable (fun y => Real.exp (-(b * y ^ 2))) ν)
    (hbound : ∃ A, ∀ n, ∫ y, Real.exp (-(b * y ^ 2)) ∂μ n ≤ A) :
    Tendsto (fun n => ∫ y, Real.exp (-(a * y ^ 2)) ∂μ n) atTop
      (𝓝 (∫ y, Real.exp (-(a * y ^ 2)) ∂ν)) := by
  obtain ⟨A, hA⟩ := hbound
  -- Compare the cutoff error with the slower Gaussian for any measure with that integral.
  have key : ∀ ρ : Measure ℝ, Integrable (fun y => Real.exp (-(b * y ^ 2))) ρ → ∀ K : ℕ,
      |∫ y, Real.exp (-(a * y ^ 2)) ∂ρ -
          ∫ y, Real.exp (-(a * y ^ 2)) * max 0 (min 1 ((K : ℝ) + 1 - |y|)) ∂ρ| ≤
        Real.exp (-((a - b) * (K : ℝ) ^ 2)) * ∫ y, Real.exp (-(b * y ^ 2)) ∂ρ := by
    intro ρ hρ K
    have hea : ∀ y : ℝ, Real.exp (-(a * y ^ 2)) ≤ Real.exp (-(b * y ^ 2)) := fun y =>
      Real.exp_le_exp.2 (by nlinarith [sq_nonneg y])
    have hIa : Integrable (fun y => Real.exp (-(a * y ^ 2))) ρ :=
      hρ.mono' (by fun_prop : Continuous fun y : ℝ => Real.exp (-(a * y ^ 2))).aestronglyMeasurable
        (ae_of_all _ fun y => by
          rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
          exact hea y)
    have hIψ : Integrable
        (fun y => Real.exp (-(a * y ^ 2)) * max 0 (min 1 ((K : ℝ) + 1 - |y|))) ρ :=
      hIa.mono' (by fun_prop : Continuous fun y : ℝ =>
          Real.exp (-(a * y ^ 2)) * max 0 (min 1 ((K : ℝ) + 1 - |y|))).aestronglyMeasurable
        (ae_of_all _ fun y => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (cutoff_nonneg _ _))]
        exact mul_le_of_le_one_right (Real.exp_pos _).le (cutoff_le_one _ _))
    rw [← integral_sub hIa hIψ, ← integral_const_mul, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le (hρ.const_mul _) (ae_of_all _ fun y => ?_)
    have h1 := cutoff_le_one (K : ℝ) y
    rw [Real.norm_eq_abs, ← mul_one_sub,
      abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (by linarith))]
    exact exp_mul_one_sub_cutoff_le hba.le (Nat.cast_nonneg K)
  -- The Gaussian tail factor tends to zero as the cutoff radius grows.
  have hc : Tendsto (fun K : ℕ => Real.exp (-((a - b) * (K : ℝ) ^ 2))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (Tendsto.const_mul_atTop (sub_pos.2 hba)
      ((tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop))
  -- Choose a cutoff controlling both tails and use vague convergence on its compact support.
  refine tendsto_of_forall_approx fun ε hε => ?_
  obtain ⟨K, hK⟩ := ((tendsto_order.1 (hc.mul_const
    (max A 0 + |∫ y, Real.exp (-(b * y ^ 2)) ∂ν|))).2 ε (by simpa using hε)).exists
  have hcK : 0 ≤ Real.exp (-((a - b) * (K : ℝ) ^ 2)) := (Real.exp_pos _).le
  refine ⟨fun n => ∫ y, Real.exp (-(a * y ^ 2)) * max 0 (min 1 ((K : ℝ) + 1 - |y|)) ∂μ n,
    ∫ y, Real.exp (-(a * y ^ 2)) * max 0 (min 1 ((K : ℝ) + 1 - |y|)) ∂ν,
    hvague _ (by fun_prop) (hasCompactSupport_cutoff (K : ℝ)).mul_left, fun n => ?_, ?_⟩
  · refine (key (μ n) (hint n) K).trans (le_trans ?_ hK.le)
    refine mul_le_mul_of_nonneg_left ?_ hcK
    have := hA n
    have := le_max_left A 0
    have := abs_nonneg (∫ y, Real.exp (-(b * y ^ 2)) ∂ν)
    linarith
  · refine (key ν hintν K).trans (le_trans ?_ hK.le)
    refine mul_le_mul_of_nonneg_left ?_ hcK
    have := le_abs_self (∫ y, Real.exp (-(b * y ^ 2)) ∂ν)
    have := le_max_right A 0
    linarith

/-- a vague limit inherits a uniform bound on Gaussian integrals, as a lower integral
(`prop:IC:musat`). -/
theorem lintegral_exp_le_of_vague {μ : ℕ → Measure ℝ} {ν : Measure ℝ} {b A : ℝ}
    (hν : IsFiniteMeasureOnCompacts ν)
    (hvague : ∀ ψ : ℝ → ℝ, Continuous ψ → HasCompactSupport ψ →
      Tendsto (fun n => ∫ x, ψ x ∂μ n) atTop (𝓝 (∫ x, ψ x ∂ν)))
    (hint : ∀ n, Integrable (fun y => Real.exp (-(b * y ^ 2))) (μ n))
    (hbound : ∀ n, ∫ y, Real.exp (-(b * y ^ 2)) ∂μ n ≤ A) :
    ∫⁻ y, ENNReal.ofReal (Real.exp (-(b * y ^ 2))) ∂ν ≤ ENNReal.ofReal A := by
  have := hν
  let g : ℕ → ℝ → ℝ := fun K y =>
    Real.exp (-(b * y ^ 2)) * max 0 (min 1 ((K : ℝ) + 1 - |y|))
  have hg : ∀ K, Continuous (g K) := by intro K; fun_prop
  have hcomp : ∀ K, HasCompactSupport (g K) := fun K =>
    (hasCompactSupport_cutoff (K : ℝ)).mul_left
  have h0 : ∀ K y, 0 ≤ g K y := fun K y =>
    mul_nonneg (Real.exp_pos _).le (cutoff_nonneg _ _)
  have hle : ∀ K y, g K y ≤ Real.exp (-(b * y ^ 2)) := fun K y =>
    mul_le_of_le_one_right (Real.exp_pos _).le (cutoff_le_one _ _)
  have hiμ : ∀ K n, Integrable (g K) (μ n) := fun K n =>
    (hint n).mono' (hg K).aestronglyMeasurable (ae_of_all _ fun y => by
      rw [Real.norm_eq_abs, abs_of_nonneg (h0 K y)]
      exact hle K y)
  have hiν : ∀ K, Integrable (g K) ν := fun K =>
    (hg K).integrable_of_hasCompactSupport (hcomp K)
  have hA : ∀ K, ∫ y, g K y ∂ν ≤ A := by
    intro K
    apply le_of_tendsto' (hvague (g K) (hg K) (hcomp K))
    intro n
    exact (integral_mono (hiμ K n) (hint n) (hle K)).trans (hbound n)
  apply lintegral_ofReal_le_of_tendsto hg h0 hiν _ hA
  intro y
  simpa only [g, mul_one] using (tendsto_const_nhds.mul (tendsto_cutoff y) :
    Tendsto (fun K : ℕ => Real.exp (-(b * y ^ 2)) *
      max 0 (min 1 ((K : ℝ) + 1 - |y|))) atTop (𝓝 (Real.exp (-(b * y ^ 2)) * 1)))

end GreensCDRP

end
