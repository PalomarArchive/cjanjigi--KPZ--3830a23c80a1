module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
public import Mathlib.Analysis.Normed.Group.Constructions

/-! # Dominated differentiation for bounded exponential mixtures

Auxiliary general calculus for the bounded-kernel mixtures in [BI-4.3].
-/

@[expose] public section

open MeasureTheory Filter TopologicalSpace
open scoped Topology ContDiff

universe u v w

namespace GaussianAnalysis

section Weighted
variable {E : Type u} {A : Type v} {F : Type w}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SeparableSpace E]
    [MeasurableSpace A] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (ν : Measure A) [IsFiniteMeasure ν]
    (k : A → E) (hk : Measurable k) (R : ℝ) (hR : 0 ≤ R)
    (hbound : ∀ a, ‖k a‖ ≤ R)
    (v : A → F) (hv : StronglyMeasurable v) (S : ℝ) (hS : 0 ≤ S)
    (hvbound : ∀ a, ‖v a‖ ≤ S)

include hk hbound hv hvbound

/-- The exponential times a bounded vector is integrable at every coordinate,
as required for differentiation in [BI-4.3]. -/
theorem integrable_exp_inner_smul (b : E) :
    Integrable (fun a => Real.exp (inner ℝ (k a) b - ‖k a‖ ^ 2 / 2) • v a) ν := by
  have hm : StronglyMeasurable (fun a => Real.exp (inner ℝ (k a) b - ‖k a‖ ^ 2 / 2)) :=
    (((hk.inner measurable_const).sub (hk.norm.pow_const 2 |>.div_const 2)).exp).stronglyMeasurable
  refine Integrable.of_bound (hm.smul hv).aestronglyMeasurable
    (Real.exp (R * ‖b‖) * S) (ae_of_all _ fun a => ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  apply mul_le_mul _ (hvbound a) (norm_nonneg _) (Real.exp_pos _).le
  apply Real.exp_le_exp.mpr
  have hi := (real_inner_le_norm (k a) b).trans
    (mul_le_mul_of_nonneg_right (hbound a) (norm_nonneg b))
  linarith only [hi, sq_nonneg ‖k a‖]

include hR

/-- Differentiation inserts the rank-one map associated with the bounded kernel.
A unit ball gives a constant integrable derivative majorant, as in [BI-4.3]. -/
theorem hasFDerivAt_integral_exp_inner_smul (b : E) :
    HasFDerivAt (fun x => ∫ a, Real.exp (inner ℝ (k a) x - ‖k a‖ ^ 2 / 2) • v a ∂ν)
      (∫ a, Real.exp (inner ℝ (k a) b - ‖k a‖ ^ 2 / 2) •
        (innerSL ℝ (k a)).smulRight (v a) ∂ν) b := by
  let v' : A → E →L[ℝ] F := fun a => (innerSL ℝ (k a)).smulRight (v a)
  have hv' : StronglyMeasurable v' := by
    exact ((ContinuousLinearMap.smulRightL ℝ E F).continuous₂.comp_stronglyMeasurable
      (((innerSL ℝ).continuous.comp_stronglyMeasurable hk.stronglyMeasurable).prodMk hv))
  have hv'bound (a : A) : ‖v' a‖ ≤ R * S := by
    rw [ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm]
    exact mul_le_mul (hbound a) (hvbound a) (norm_nonneg _) hR
  have hd (a : A) (x : E) : HasFDerivAt
      (fun x => Real.exp (inner ℝ (k a) x - ‖k a‖ ^ 2 / 2) • v a)
      (Real.exp (inner ℝ (k a) x - ‖k a‖ ^ 2 / 2) • v' a) x := by
    have hh := (((innerSL ℝ (k a)).hasFDerivAt (x := x)).sub_const
      (‖k a‖ ^ 2 / 2)).exp.smul_const (v a)
    convert hh using 1 <;> ext y <;> simp [v', smul_smul]
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (s := Metric.ball b 1) (bound := fun _ => Real.exp (R * (‖b‖ + 1)) * (R * S))
    (Metric.ball_mem_nhds b zero_lt_one)
    (Eventually.of_forall fun x =>
      (integrable_exp_inner_smul ν k hk R hbound v hv S hvbound x).aestronglyMeasurable)
    (integrable_exp_inner_smul ν k hk R hbound v hv S hvbound b)
    (integrable_exp_inner_smul ν k hk R hbound v' hv' (R * S) hv'bound b).aestronglyMeasurable
    (ae_of_all _ fun a x hx => ?_) (integrable_const _) (ae_of_all _ fun a x _ => hd a x)
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  apply mul_le_mul _ (hv'bound a) (norm_nonneg _) (Real.exp_pos _).le
  apply Real.exp_le_exp.mpr
  have hx' : ‖x‖ ≤ ‖b‖ + 1 := by
    have ht := norm_add_le (x - b) b
    have hd : ‖x - b‖ < 1 := by simpa only [Metric.mem_ball, dist_eq_norm] using hx
    rw [sub_add_cancel] at ht
    linarith only [ht, hd]
  have hi := (real_inner_le_norm (k a) x).trans
    (mul_le_mul (hbound a) hx' (norm_nonneg _) hR)
  linarith only [hi, sq_nonneg ‖k a‖]

end Weighted

/-- Every finite derivative of a bounded exponential mixture is continuous.
The induction uses the same domination estimate for vector-valued insertions
at each order; this supplies the smoothness step of [BI-4.3]. -/
theorem contDiff_nat_integral_exp_inner_smul
    {E : Type u} {A : Type v}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SeparableSpace E]
    [MeasurableSpace A] (ν : Measure A) [IsFiniteMeasure ν]
    (k : A → E) (hk : Measurable k) (R : ℝ) (hR : 0 ≤ R)
    (hbound : ∀ a, ‖k a‖ ≤ R) (n : ℕ) :
    ∀ {F : Type (max u w)} [NormedAddCommGroup F] [NormedSpace ℝ F]
      [CompleteSpace F] (v : A → F), StronglyMeasurable v →
      ∀ (S : ℝ), (∀ a, ‖v a‖ ≤ S) →
      ContDiff ℝ n (fun x => ∫ a,
        Real.exp (inner ℝ (k a) x - ‖k a‖ ^ 2 / 2) • v a ∂ν) := by
  induction n with
  | zero =>
    intro F _ _ _ v hv S hvbound
    exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr (fun x =>
      (hasFDerivAt_integral_exp_inner_smul ν k hk R hR hbound v hv S hvbound x).continuousAt))
  | succ n ih =>
    intro F _ _ _ v hv S hvbound
    have hd := fun x =>
      hasFDerivAt_integral_exp_inner_smul ν k hk R hR hbound v hv S hvbound x
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_fderiv]
    refine ⟨fun x => (hd x).differentiableAt, by simp, ?_⟩
    have heq : fderiv ℝ (fun x => ∫ a,
        Real.exp (inner ℝ (k a) x - ‖k a‖ ^ 2 / 2) • v a ∂ν) =
        fun x => ∫ a, Real.exp (inner ℝ (k a) x - ‖k a‖ ^ 2 / 2) •
          (innerSL ℝ (k a)).smulRight (v a) ∂ν := funext fun x => (hd x).fderiv
    rw [heq]
    refine ih (fun a => (innerSL ℝ (k a)).smulRight (v a)) ?_ (R * S) ?_
    · exact (ContinuousLinearMap.smulRightL ℝ E F).continuous₂.comp_stronglyMeasurable
        (((innerSL ℝ).continuous.comp_stronglyMeasurable hk.stronglyMeasurable).prodMk hv)
    · intro a
      rw [ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm]
      exact mul_le_mul (hbound a) (hvbound a) (norm_nonneg _) hR

/-- A bounded Hilbert kernel has a smooth scalar exponential mixture, by
iterated dominated differentiation as used in [BI-4.3]. -/
theorem contDiff_integral_exp_inner
    {E : Type u} {A : Type v}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SeparableSpace E]
    [MeasurableSpace A] (ν : Measure A) [IsFiniteMeasure ν]
    (k : A → E) (hk : Measurable k) (R : ℝ) (hR : 0 ≤ R)
    (hbound : ∀ a, ‖k a‖ ≤ R) :
    ContDiff ℝ ∞ (fun x => ∫ a,
      Real.exp (inner ℝ (k a) x - ‖k a‖ ^ 2 / 2) ∂ν) := by
  -- The product codomain keeps the scalar insertion in the domain's universe.
  apply contDiff_infty.mpr
  intro n
  have hvb : ∀ _ : A, ‖((0 : E), (1 : ℝ))‖ ≤ (1 : ℝ) := fun _ => by simp
  have hs := contDiff_nat_integral_exp_inner_smul ν k hk R hR hbound n
    (fun _ => ((0 : E), (1 : ℝ))) stronglyMeasurable_const 1 hvb
  have hc := (ContinuousLinearMap.snd ℝ E ℝ).contDiff.comp hs
  have heq : (fun x => (ContinuousLinearMap.snd ℝ E ℝ)
      (∫ a, Real.exp (inner ℝ (k a) x - ‖k a‖ ^ 2 / 2) • ((0 : E), (1 : ℝ)) ∂ν)) =
      (fun x => ∫ a, Real.exp (inner ℝ (k a) x - ‖k a‖ ^ 2 / 2) ∂ν) := by
    funext x
    rw [← (ContinuousLinearMap.snd ℝ E ℝ).integral_comp_comm
      (integrable_exp_inner_smul ν k hk R hbound _ stronglyMeasurable_const 1
        hvb x)]
    change (∫ a, Real.exp (inner ℝ (k a) x - ‖k a‖ ^ 2 / 2) * 1 ∂ν) = _
    simp only [mul_one]
  exact heq ▸ hc

end GaussianAnalysis
