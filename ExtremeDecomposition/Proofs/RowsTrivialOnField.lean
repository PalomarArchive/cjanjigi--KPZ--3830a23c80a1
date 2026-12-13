module

public import ExtremeDecomposition.Provider.Core.Decomposition.TrivialFieldIffConstantConditionalProbabilities
public import ExtremeDecomposition.Provider.Core.KernelInvariance.SufficientStatisticForIffCommonConditionalKernel
public import ExtremeDecomposition.Frozen.Core.Sufficiency.IsSeparableClass
public import ExtremeDecomposition.Frozen.Core.Sufficiency.HasRowsInClass
public import Mathlib.Probability.Moments.Variance

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter

namespace ExtremeDecomposition

private theorem integral_sq_sub_eq {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Ω → ℝ) (c : ℝ)
    (hf : Integrable f μ) (hf₂ : Integrable (fun x => f x ^ 2) μ)
    (hmean : ∫ x, f x ∂μ = c) :
    Integrable (fun x => (f x - c) ^ 2) μ ∧
      ∫ x, (f x - c) ^ 2 ∂μ = (∫ x, f x ^ 2 ∂μ) - c ^ 2 := by
  have hL₂ := (memLp_two_iff_integrable_sq hf.1).mpr hf₂
  refine ⟨(hL₂.sub (memLp_const c)).integrable_sq, ?_⟩
  rw [← hmean, ← variance_eq_integral hf.1.aemeasurable, variance_eq_sub hL₂]
  rfl

private theorem ae_row_evaluation_constant {Ω : Type*} [m : MeasurableSpace Ω]
    (M : Set (@ProbabilityMeasure Ω m)) (m₀ : MeasurableSpace Ω) (Q : @MarkovKernel Ω m)
    (hcond : @IsCommonConditionalKernel Ω m M m₀ Q)
    (hrows : @HasRowsInClass Ω m M Q) (A : Set Ω) (hA : MeasurableSet[m] A)
    (P : @ProbabilityMeasure Ω m) (hP : P ∈ M) :
    ∀ᵐ ω ∂(P : @Measure Ω m), ∀ᵐ x ∂(Q.val ω),
      (Q.val x A).toReal = (Q.val ω A).toReal := by
  let : MeasurableSpace Ω := m
  let : IsMarkovKernel Q.val := Q.property
  let g : Ω → ℝ := fun ω => (Q.val ω A).toReal
  let Y : Ω → ℝ := fun ω => g ω ^ 2
  have hg : Measurable g := (Q.val.measurable_coe hA).ennreal_toReal
  have hg_bound : ∀ ω, ‖g ω‖ ≤ 1 := by
    intro ω
    rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    exact measureReal_le_one
  have hY : Measurable Y := hg.pow_const 2
  have hY_bound : ∀ ω, ‖Y ω‖ ≤ 1 := by
    intro ω
    simpa only [Y, norm_pow, one_pow] using pow_le_pow_left₀ (norm_nonneg _) (hg_bound ω) 2
  have hg_int : ∀ R : ProbabilityMeasure Ω, Integrable g (R : Measure Ω) :=
    fun R => Integrable.of_bound hg.stronglyMeasurable.aestronglyMeasurable 1
      (ae_of_all _ hg_bound)
  have hY_int : ∀ R : ProbabilityMeasure Ω, Integrable Y (R : Measure Ω) :=
    fun R => Integrable.of_bound hY.stronglyMeasurable.aestronglyMeasurable 1
      (ae_of_all _ hY_bound)
  -- On M, integrating the conditional evaluation gives the original probability.
  have hmean : ∀ R ∈ M, ∫ x, g x ∂(R : Measure Ω) = (R : Measure Ω).real A := by
    intro R hR
    calc
      _ = ∫ x, (R : Measure Ω)[A.indicator (fun _ : Ω => (1 : ℝ)) | m₀] x
          ∂(R : Measure Ω) := (integral_congr_ae (hcond.2 R hR A hA).2).symm
      _ = ∫ x, A.indicator (fun _ : Ω => (1 : ℝ)) x ∂(R : Measure Ω) :=
        integral_condExp hcond.1
      _ = (R : Measure Ω).real A := integral_indicator_one hA
  -- Dynkin (3.9), first form: use this identity only for laws in M (DY-E24).
  have hvariance : ∀ R ∈ M,
      Integrable (fun x => (g x - (R : Measure Ω).real A) ^ 2) (R : Measure Ω) ∧
        (∫ x, (g x - (R : Measure Ω).real A) ^ 2 ∂(R : Measure Ω)) =
          (∫ x, Y x ∂(R : Measure Ω)) - (R : Measure Ω).real A ^ 2 := by
    intro R hR
    exact integral_sq_sub_eq (R : Measure Ω) g _ (hg_int R) (hY_int R) (hmean R hR)
  -- Apply (3.20) to the bounded squared evaluation Y_A.
  have hstat := (sufficientStatisticFor_iff_commonConditionalKernel_provider
    (m := m) M m₀ Q).mpr hcond
  obtain ⟨QY, haction, hconditional⟩ := hstat.2 Y ⟨hY, 1, hY_bound⟩
  have hQY : QY = fun ω => ∫ x, Y x ∂(Q.val ω) :=
    funext fun ω => (haction ω).2
  have hQY_int : Integrable QY (P : Measure Ω) :=
    integrable_condExp.congr (hconditional P hP).2
  -- Dynkin (3.11): conditional expectation preserves the integral of Y_A.
  have hzero : ∫ ω, QY ω - Y ω ∂(P : Measure Ω) = 0 := by
    rw [integral_sub hQY_int (hY_int P),
      ← integral_congr_ae (hconditional P hP).2, integral_condExp hcond.1, sub_self]
  have hnonneg : 0 ≤ᵐ[(P : Measure Ω)] fun ω => QY ω - Y ω := by
    filter_upwards [hrows P hP] with ω hω
    have hv := (hvariance (kernelRow Q ω) hω).2
    change (∫ x, (g x - g ω) ^ 2 ∂(Q.val ω)) =
      (∫ x, Y x ∂(Q.val ω)) - Y ω at hv
    rw [hQY]
    exact hv ▸ integral_nonneg (fun x => sq_nonneg (g x - g ω))
  -- A nonnegative integrable discrepancy of mean zero vanishes almost surely.
  have hae_zero := (integral_eq_zero_iff_of_nonneg_ae hnonneg
    (hQY_int.sub (hY_int P))).mp hzero
  filter_upwards [hae_zero, hrows P hP] with ω hω hmem
  have hv := hvariance (kernelRow Q ω) hmem
  have hv_zero : ∫ x, (g x - g ω) ^ 2 ∂(Q.val ω) = 0 := by
    calc
      _ = QY ω - Y ω := by rw [hQY]; exact hv.2
      _ = 0 := hω
  have hsq_zero := (integral_eq_zero_iff_of_nonneg
    (fun x => sq_nonneg (g x - g ω)) hv.1).mp hv_zero
  filter_upwards [hsq_zero] with x hx
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hx)

/-- Dynkin Theorem 3.1, step 3°, (3.10)–(3.11): almost every conditional row
belongs to the class and is trivial on the sufficient field. -/
theorem ae_rows_trivial {Ω : Type*} [m : MeasurableSpace Ω]
    (M : Set (@ProbabilityMeasure Ω m)) (m₀ : MeasurableSpace Ω) (Q : @MarkovKernel Ω m)
    (hsep : @IsSeparableClass Ω m M) (hcond : @IsCommonConditionalKernel Ω m M m₀ Q)
    (hrows : @HasRowsInClass Ω m M Q) :
    ∀ P ∈ M, ∀ᵐ ω ∂(P : @Measure Ω m),
      @kernelRow Ω m Q ω ∈ M ∧ @IsTrivialOn Ω m (@kernelRow Ω m Q ω) m₀ := by
  classical
  let : MeasurableSpace Ω := m
  obtain ⟨𝒜, hcount, hmeas, hseparate⟩ := hsep
  intro P hP
  -- Intersect the zero-variance events for the countably many separating tests.
  have htests : ∀ A ∈ 𝒜, ∀ᵐ ω ∂(P : Measure Ω), ∀ᵐ x ∂(Q.val ω),
      (Q.val x A).toReal = (Q.val ω A).toReal := by
    intro A hA
    exact ae_row_evaluation_constant M m₀ Q hcond hrows A (hmeas A hA) P hP
  have hall := (ae_ball_iff hcount).mpr htests
  filter_upwards [hall, hrows P hP] with ω hω hmem
  refine ⟨hmem, ?_⟩
  -- Inside each row in M, the separating evaluations identify almost every row.
  have heq : ∀ᵐ x ∂(kernelRow Q ω : Measure Ω), kernelRow Q x = kernelRow Q ω := by
    have hinner := (ae_ball_iff hcount).mpr hω
    filter_upwards [hinner, hrows (kernelRow Q ω) hmem] with x hx hxmem
    apply hseparate _ hxmem _ hmem
    intro A hA
    exact (ENNReal.toReal_eq_toReal_iff'
      (measure_ne_top _ _) (measure_ne_top _ _)).mp (hx A hA)
  -- Step 1° turns constant conditional probabilities into field triviality.
  apply (trivialField_iff_constant_conditionalProbabilities_provider
    (m := m) (kernelRow Q ω) m₀ hcond.1).2.mpr
  intro A hA
  refine ⟨(hcond.2 (kernelRow Q ω) hmem A hA).1, ?_⟩
  apply (hcond.2 (kernelRow Q ω) hmem A hA).2.trans
  filter_upwards [heq] with x hx
  change ((kernelRow Q x : Measure Ω) A).toReal = (kernelRow Q ω : Measure Ω).real A
  rw [hx]
  rfl

end ExtremeDecomposition

end
