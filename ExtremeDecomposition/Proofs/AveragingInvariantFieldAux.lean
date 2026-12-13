module

public import ExtremeDecomposition.Frozen.Core.KernelInvariance.HasAveragingProperty
public import ExtremeDecomposition.Frozen.Core.KernelInvariance.IsInvariantField
public import Mathlib.Probability.Kernel.MeasurableIntegral
public import Mathlib.Topology.ContinuousMap.Weierstrass
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology

namespace ExtremeDecomposition

variable {Ω : Type*} [m : MeasurableSpace Ω]

/-- Bounded tests in Dynkin (3.16) are integrable against every finite measure. -/
theorem IsBoundedMeasurable.integrable {f : Ω → ℝ}
    (hf : IsBoundedMeasurable m f) (μ : Measure Ω) [IsFiniteMeasure μ] :
    Integrable f μ := by
  obtain ⟨C, hC⟩ := hf.2
  exact (integrable_const C).mono' hf.1.aestronglyMeasurable
    (Eventually.of_forall fun x => (Real.norm_eq_abs (f x)).symm ▸ hC x)

/-- Constants are bounded tests in Dynkin (3.16). -/
theorem isBoundedMeasurable_const (c : ℝ) :
    IsBoundedMeasurable m (fun _ : Ω => c) :=
  ⟨measurable_const, |c|, fun _ => le_rfl⟩

/-- Sums of bounded tests are bounded tests, as used in Dynkin Theorem 3.3, 3°. -/
theorem IsBoundedMeasurable.add {f g : Ω → ℝ}
    (hf : IsBoundedMeasurable m f) (hg : IsBoundedMeasurable m g) :
    IsBoundedMeasurable m (fun x => f x + g x) := by
  obtain ⟨C, hC⟩ := hf.2
  obtain ⟨D, hD⟩ := hg.2
  exact ⟨hf.1.add hg.1, C + D, fun x =>
    (abs_add_le (f x) (g x)).trans (add_le_add (hC x) (hD x))⟩

/-- Products of bounded tests are bounded tests, as used in Dynkin (3.21). -/
theorem IsBoundedMeasurable.mul {f g : Ω → ℝ}
    (hf : IsBoundedMeasurable m f) (hg : IsBoundedMeasurable m g) :
    IsBoundedMeasurable m (fun x => f x * g x) := by
  obtain ⟨C, hC⟩ := hf.2
  obtain ⟨D, hD⟩ := hg.2
  refine ⟨hf.1.mul hg.1, |C| * |D|, fun x => ?_⟩
  rw [abs_mul]
  exact mul_le_mul ((hC x).trans (le_abs_self C))
    ((hD x).trans (le_abs_self D)) (abs_nonneg _) (abs_nonneg _)

/-- The row integrals in Dynkin (3.16) form a bounded measurable test. -/
theorem isBoundedMeasurable_kernel_integral (Q : MarkovKernel Ω)
    {f : Ω → ℝ} (hf : IsBoundedMeasurable m f) :
    (∀ x, Integrable f (Q.val x)) ∧
      IsBoundedMeasurable m (fun x => ∫ y, f y ∂Q.val x) := by
  let : IsMarkovKernel Q.val := Q.property
  refine ⟨fun x => hf.integrable (Q.val x), ?_⟩
  obtain ⟨C, hC⟩ := hf.2
  refine ⟨hf.1.stronglyMeasurable.integral_kernel.measurable, C, fun x => ?_⟩
  have h := norm_integral_le_of_norm_le_const (μ := Q.val x)
    (Eventually.of_forall fun y => (Real.norm_eq_abs (f y)).symm ▸ hC y)
  simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using h

/-- Kernel actions in Dynkin (3.16) are unique pointwise. -/
theorem KernelActsOnFunction.unique {Q : MarkovKernel Ω} {f g h : Ω → ℝ}
    (hg : KernelActsOnFunction Q f g) (hh : KernelActsOnFunction Q f h) : g = h := by
  funext x
  exact (hg x).2.trans (hh x).2.symm

/-- Constants are fixed by a Markov operator, as used in Dynkin Theorem 3.3, 3°. -/
theorem kernelActsOnFunction_const (Q : MarkovKernel Ω) (c : ℝ) :
    KernelActsOnFunction Q (fun _ => c) (fun _ => c) := by
  let : IsMarkovKernel Q.val := Q.property
  intro x
  exact ⟨integrable_const c, by simp only [integral_const, probReal_univ, one_smul]⟩

/-- Fixed tests are closed under addition in Dynkin Theorem 3.3, 3°. -/
theorem kernelActsOnFunction_add_self {Q : MarkovKernel Ω} {f g : Ω → ℝ}
    (hf : KernelActsOnFunction Q f f) (hg : KernelActsOnFunction Q g g) :
    KernelActsOnFunction Q (fun x => f x + g x) (fun x => f x + g x) := by
  intro x
  refine ⟨(hf x).1.add (hg x).1, ?_⟩
  rw [integral_add (hf x).1 (hg x).1, ← (hf x).2, ← (hg x).2]

/-- Equation (3.21) closes the fixed bounded tests under products in Dynkin
Theorem 3.3, 3°. -/
theorem kernelActsOnFunction_mul_self {Q : MarkovKernel Ω}
    (havg : HasAveragingProperty Q) {f g : Ω → ℝ}
    (hf : IsBoundedMeasurable m f) (hg : IsBoundedMeasurable m g)
    (hff : KernelActsOnFunction Q f f) (hgg : KernelActsOnFunction Q g g) :
    KernelActsOnFunction Q (fun x => f x * g x) (fun x => f x * g x) := by
  obtain ⟨Qf, Qg, Qfg, hQf, hQg, hQfg, heq⟩ := havg f g hf hg
  have hfEq := hQf.unique hff
  have hgEq := hQg.unique hgg
  subst Qf
  subst Qg
  have hfgEq : Qfg = fun x => f x * g x := funext heq
  exact hfgEq ▸ hQfg

/-- Bounded pointwise limits preserve fixed tests in Dynkin Theorem 3.3, 3°.
Dominated convergence supplies the bounded monotone convergence step. -/
theorem kernelActsOnFunction_bounded_limit {Q : MarkovKernel Ω}
    {F : ℕ → Ω → ℝ} {f : Ω → ℝ} (hF : ∀ n, Measurable (F n))
    (hfix : ∀ n, KernelActsOnFunction Q (F n) (F n))
    (hf : IsBoundedMeasurable m f) (C : ℝ)
    (hC : ∀ n x, |F n x| ≤ C)
    (hlim : ∀ x, Tendsto (fun n => F n x) atTop (𝓝 (f x))) :
    KernelActsOnFunction Q f f := by
  let : IsMarkovKernel Q.val := Q.property
  intro x
  refine ⟨hf.integrable (Q.val x), ?_⟩
  have hint := tendsto_integral_of_dominated_convergence (μ := Q.val x)
    (fun _ => C) (fun n => (hF n).aestronglyMeasurable) (integrable_const C)
    (fun n => Eventually.of_forall fun y => by
      simpa only [Real.norm_eq_abs] using hC n y)
    (Eventually.of_forall hlim)
  have hval : (fun n => ∫ y, F n y ∂Q.val x) = fun n => F n x :=
    funext fun n => (hfix n x).2.symm
  rw [hval] at hint
  exact tendsto_nhds_unique (hlim x) hint

/-- Polynomial transformations preserve fixed bounded tests in Dynkin Theorem
3.3, 3°, by linearity and the product identity (3.21). -/
theorem kernelActsOnFunction_polynomial_self {Q : MarkovKernel Ω}
    (havg : HasAveragingProperty Q) {f : Ω → ℝ}
    (hf : IsBoundedMeasurable m f) (hfix : KernelActsOnFunction Q f f)
    (p : Polynomial ℝ) :
    IsBoundedMeasurable m (fun x => p.eval (f x)) ∧
      KernelActsOnFunction Q (fun x => p.eval (f x)) (fun x => p.eval (f x)) := by
  induction p using Polynomial.induction_on with
  | C c =>
    simpa only [Polynomial.eval_C] using
      And.intro (isBoundedMeasurable_const c) (kernelActsOnFunction_const Q c)
  | add p q hp hq =>
    simpa only [Polynomial.eval_add] using
      And.intro (hp.1.add hq.1) (kernelActsOnFunction_add_self hp.2 hq.2)
  | monomial n c hp =>
    simpa only [pow_succ, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_C, Polynomial.eval_pow, mul_assoc] using
      And.intro (hp.1.mul hf) (kernelActsOnFunction_mul_self havg hp.1 hf hp.2 hfix)

/-- Continuous bounded transformations preserve fixed tests in Dynkin Theorem
3.3, 3°. Polynomial approximation makes explicit the continuous part of the
functional monotone-class argument. -/
theorem kernelActsOnFunction_continuous_comp_self {Q : MarkovKernel Ω}
    (havg : HasAveragingProperty Q) {f : Ω → ℝ}
    (hf : IsBoundedMeasurable m f) (hfix : KernelActsOnFunction Q f f)
    {φ : ℝ → ℝ} (hφ : Continuous φ) (D : ℝ) (hD : ∀ t, |φ t| ≤ D) :
    KernelActsOnFunction Q (fun x => φ (f x)) (fun x => φ (f x)) := by
  let : IsMarkovKernel Q.val := Q.property
  have hφf : IsBoundedMeasurable m (fun x => φ (f x)) :=
    ⟨hφ.measurable.comp hf.1, D, fun x => hD (f x)⟩
  obtain ⟨C, hC⟩ := hf.2
  have hmem (x : Ω) : f x ∈ Icc (-C) C := abs_le.mp (hC x)
  intro x
  refine ⟨hφf.integrable (Q.val x), eq_of_forall_dist_le fun ε hε => ?_⟩
  -- Approximate on the bounded range of the fixed test.
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn (-C) C φ
    hφ.continuousOn (ε / 2) (half_pos hε)
  obtain ⟨hpm, hpfix⟩ := kernelActsOnFunction_polynomial_self havg hf hfix p
  have herr : |∫ y, p.eval (f y) - φ (f y) ∂Q.val x| ≤ ε / 2 := by
    have h := norm_integral_le_of_norm_le_const (μ := Q.val x)
      (f := fun y => p.eval (f y) - φ (f y)) (C := ε / 2)
      (Eventually.of_forall fun y => by
        simpa only [Real.norm_eq_abs] using (hp (f y) (hmem y)).le)
    simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using h
  -- The Markov integral has norm at most one, so the two approximation errors vanish.
  rw [integral_sub (hpm.integrable (Q.val x)) (hφf.integrable (Q.val x)),
    ← (hpfix x).2] at herr
  rw [Real.dist_eq]
  calc
    |φ (f x) - ∫ y, φ (f y) ∂Q.val x| =
        |(φ (f x) - p.eval (f x)) + (p.eval (f x) - ∫ y, φ (f y) ∂Q.val x)| :=
      congrArg abs (by ring)
    _ ≤ |φ (f x) - p.eval (f x)| +
        |p.eval (f x) - ∫ y, φ (f y) ∂Q.val x| := abs_add_le _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add (by
      rw [abs_sub_comm]
      exact (hp (f x) (hmem x)).le) herr
    _ = ε := add_halves ε

end ExtremeDecomposition

end
