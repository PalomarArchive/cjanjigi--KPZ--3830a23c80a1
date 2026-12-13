module

public import ExtremeDecomposition.Frozen.Core.Sufficiency.IsCommonConditionalKernel
public import ExtremeDecomposition.Frozen.Core.KernelInvariance.IsSufficientStatisticFor
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Probability.Kernel.MeasurableIntegral
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace ExtremeDecomposition

/-- Dynkin §3.3, (3.20): testing a sufficient statistic on indicators gives
its common conditional probabilities. -/
theorem IsSufficientStatisticFor.isCommonConditionalKernel {Ω : Type*}
    [m : MeasurableSpace Ω] {M : Set (@ProbabilityMeasure Ω m)}
    {m₀ : MeasurableSpace Ω} {Q : @MarkovKernel Ω m}
    (hQ : @IsSufficientStatisticFor Ω m M m₀ Q) : @IsCommonConditionalKernel Ω m M m₀ Q := by
  refine ⟨hQ.1, ?_⟩
  intro P hP A hA
  -- Indicators are bounded measurable tests in (3.20).
  have hbounded : IsBoundedMeasurable m (A.indicator (fun _ : Ω => (1 : ℝ))) := by
    refine ⟨measurable_const.indicator hA, 1, ?_⟩
    intro ω
    by_cases hω : ω ∈ A <;> simp [hω]
  obtain ⟨Qf, haction, hconditional⟩ := hQ.2 _ hbounded
  -- The row integral of an indicator is the corresponding probability.
  have hrow : Qf = fun ω => (Q.val ω A).toReal := by
    funext ω
    rw [(haction ω).2, integral_indicator hA, setIntegral_const, smul_eq_mul, mul_one]
    rfl
  exact ⟨(hconditional P hP).1, hrow ▸ (hconditional P hP).2⟩

private theorem simple_integrable {Ω : Type*} [MeasurableSpace Ω]
    (g : SimpleFunc Ω ℝ) (μ : Measure Ω) [IsFiniteMeasure μ] : Integrable g μ := by
  obtain ⟨C, hC⟩ := g.exists_forall_norm_le
  exact Integrable.of_bound g.stronglyMeasurable.aestronglyMeasurable C (ae_of_all _ hC)

private theorem commonConditionalKernel_simple {Ω : Type*} [m : MeasurableSpace Ω]
    {M : Set (@ProbabilityMeasure Ω m)} {m₀ : MeasurableSpace Ω} {Q : @MarkovKernel Ω m}
    (hQ : @IsCommonConditionalKernel Ω m M m₀ Q) (P : @ProbabilityMeasure Ω m) (hP : P ∈ M)
    (g : @SimpleFunc Ω m ℝ) :
    (P : @Measure Ω m)[g | m₀] =ᵐ[(P : @Measure Ω m)]
      fun ω => ∫ x, g x ∂(Q.val ω) := by
  let : MeasurableSpace Ω := m
  let : IsMarkovKernel Q.val := Q.property
  induction g using SimpleFunc.induction with
  | @const c A hA =>
    have hfun : (⇑(SimpleFunc.piecewise A hA (SimpleFunc.const Ω c)
        (SimpleFunc.const Ω 0))) = c • A.indicator (fun _ : Ω => (1 : ℝ)) := by
      funext x
      by_cases hx : x ∈ A <;> simp [hx]
    rw [hfun]
    refine (condExp_smul c _ m₀).trans ?_
    filter_upwards [(hQ.2 P hP A hA).2] with ω hω
    simp only [Pi.smul_apply, smul_eq_mul, hω, integral_const_mul]
    rw [integral_indicator hA, setIntegral_const, smul_eq_mul, mul_one]
    rfl
  | @add g k _ hg hk =>
    change (P : @Measure Ω m)[(fun x => g x + k x) | m₀] =ᵐ[(P : @Measure Ω m)] _
    refine (condExp_add (simple_integrable g _) (simple_integrable k _) m₀).trans ?_
    filter_upwards [hg, hk] with ω hgω hkω
    simp only [Pi.add_apply, hgω, hkω]
    exact (integral_add (simple_integrable g _) (simple_integrable k _)).symm

/-- Dynkin §3.3, (3.20): the conditional probabilities determine the action
on every bounded measurable function by bounded simple approximation. -/
theorem sufficientStatisticFor_iff_commonConditionalKernel_provider {Ω : Type*}
    [m : MeasurableSpace Ω] (M : Set (@ProbabilityMeasure Ω m))
    (m₀ : MeasurableSpace Ω) (Q : @MarkovKernel Ω m) :
    @IsSufficientStatisticFor Ω m M m₀ Q ↔ @IsCommonConditionalKernel Ω m M m₀ Q := by
  let : MeasurableSpace Ω := m
  constructor
  · exact IsSufficientStatisticFor.isCommonConditionalKernel
  · intro hQ
    let : IsMarkovKernel Q.val := Q.property
    refine ⟨hQ.1, ?_⟩
    intro f hf
    obtain ⟨C, hC⟩ := hf.2
    let B : ℝ := max C 0
    have hB : 0 ≤ B := le_max_right _ _
    have hfB : ∀ x, ‖f x‖ ≤ B := by
      intro x
      exact (hC x).trans (le_max_left _ _)
    have hfm : StronglyMeasurable f := hf.1.stronglyMeasurable
    let fs : ℕ → SimpleFunc Ω ℝ := hfm.approxBounded B
    let F : Ω → ℝ := fun ω => ∫ x, f x ∂(Q.val ω)
    let Fs : ℕ → Ω → ℝ := fun n ω => ∫ x, fs n x ∂(Q.val ω)
    -- Approximate the bounded test by uniformly bounded simple functions.
    have hfsB : ∀ n x, ‖fs n x‖ ≤ B := hfm.norm_approxBounded_le hB
    have hfs_lim : ∀ x, Filter.Tendsto (fun n => fs n x) Filter.atTop (nhds (f x)) :=
      fun x => hfm.tendsto_approxBounded_of_norm_le (hfB x)
    have hF_meas : StronglyMeasurable F := hfm.integral_kernel
    have hFs_meas : ∀ n, StronglyMeasurable (Fs n) :=
      fun n => (fs n).stronglyMeasurable.integral_kernel
    have hF_bound : ∀ ω, ‖F ω‖ ≤ B := by
      intro ω
      simpa only [probReal_univ, mul_one] using
        (norm_integral_le_of_norm_le_const (μ := Q.val ω) (ae_of_all _ hfB))
    have hFs_bound : ∀ n ω, ‖Fs n ω‖ ≤ B := by
      intro n ω
      simpa only [probReal_univ, mul_one] using
        (norm_integral_le_of_norm_le_const (μ := Q.val ω) (ae_of_all _ (hfsB n)))
    -- Dominated convergence identifies the pointwise limit of the row integrals.
    have hFs_lim : ∀ ω, Filter.Tendsto (fun n => Fs n ω) Filter.atTop (nhds (F ω)) := by
      intro ω
      exact tendsto_integral_of_dominated_convergence (fun _ => B)
        (fun n => (fs n).stronglyMeasurable.aestronglyMeasurable) (integrable_const B)
        (fun n => ae_of_all _ (hfsB n)) (ae_of_all _ hfs_lim)
    refine ⟨F, ?_, ?_⟩
    · intro ω
      exact ⟨Integrable.of_bound hfm.aestronglyMeasurable B (ae_of_all _ hfB), rfl⟩
    intro P hP
    have hf_int : Integrable f (P : @Measure Ω m) :=
      Integrable.of_bound hfm.aestronglyMeasurable B (ae_of_all _ hfB)
    have hF_int : Integrable F (P : @Measure Ω m) :=
      Integrable.of_bound hF_meas.aestronglyMeasurable B (ae_of_all _ hF_bound)
    have hsimple : ∀ n, (P : @Measure Ω m)[fs n | m₀] =ᵐ[(P : @Measure Ω m)] Fs n :=
      fun n => commonConditionalKernel_simple hQ P hP (fs n)
    -- Simple conditional expectations supply measurability for the smaller field.
    have hFm : AEStronglyMeasurable[m₀] F (P : @Measure Ω m) := by
      let : MeasurableSpace Ω := m₀
      refine ⟨fun ω => Filter.limUnder Filter.atTop
        (fun n => (P : @Measure Ω m)[fs n | m₀] ω),
        StronglyMeasurable.limUnder (fun _ => stronglyMeasurable_condExp), ?_⟩
      filter_upwards [ae_all_iff.2 hsimple] with ω hω
      exact ((hFs_lim ω).congr (fun n => (hω n).symm)).limUnder_eq.symm
    -- Pass the defining conditional-expectation integrals to the limit.
    have hsets : ∀ A : Set Ω, MeasurableSet[m₀] A →
        ∫ ω in A, F ω ∂(P : @Measure Ω m) = ∫ ω in A, f ω ∂(P : @Measure Ω m) := by
      intro A hA
      have hleft := tendsto_integral_of_dominated_convergence (μ := (P : @Measure Ω m).restrict A)
        (fun _ => B) (fun n => (hFs_meas n).aestronglyMeasurable) (integrable_const B)
        (fun n => ae_of_all _ (hFs_bound n)) (ae_of_all _ hFs_lim)
      have hright := tendsto_integral_of_dominated_convergence (μ := (P : @Measure Ω m).restrict A)
        (fun _ => B) (fun n => (fs n).stronglyMeasurable.aestronglyMeasurable)
        (integrable_const B) (fun n => ae_of_all _ (hfsB n)) (ae_of_all _ hfs_lim)
      have hsame : ∀ n, ∫ ω in A, Fs n ω ∂(P : @Measure Ω m) =
          ∫ ω in A, fs n ω ∂(P : @Measure Ω m) := by
        intro n
        rw [← integral_congr_ae ((hsimple n).restrict)]
        exact setIntegral_condExp hQ.1 (simple_integrable (fs n) _) hA
      exact tendsto_nhds_unique (hleft.congr (fun n => hsame n)) hright
    exact ⟨hf_int, (ae_eq_condExp_of_forall_setIntegral_eq hQ.1 hf_int
      (fun _ _ _ => hF_int.integrableOn) (fun A hA _ => hsets A hA) hFm).symm⟩

end ExtremeDecomposition

end
