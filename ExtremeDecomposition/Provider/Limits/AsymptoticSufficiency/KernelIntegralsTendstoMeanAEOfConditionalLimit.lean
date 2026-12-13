module

public import ExtremeDecomposition.Frozen.Core.Barycentre.ExtremePoints
public import ExtremeDecomposition.Frozen.Core.Sufficiency.HasRowsInClass
public import ExtremeDecomposition.Frozen.Limits.AsymptoticSufficiency.TendstoKernelMAE
public import ExtremeDecomposition.Frozen.Limits.AsymptoticSufficiency.HasConditionalKernelLimit
public import ExtremeDecomposition.Frozen.Limits.AsymptoticSufficiency.KernelIntegralsTendstoMeanAE
public import ExtremeDecomposition.Provider.Core.KernelInvariance.SufficientStatisticForIffCommonConditionalKernel
public import ExtremeDecomposition.Provider.Core.Decomposition.TrivialFieldIffConstantConditionalProbabilities
public import ExtremeDecomposition.Proofs.TraceKernelLaw

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal

namespace ExtremeDecomposition

/-- Dynkin §4.4, after (4.4): at an extreme law, an integrable test whose
kernel integrals converge to its conditional expectation converges to its mean. -/
theorem kernelIntegralsTendstoMeanAE_of_conditional_limit_provider {Ω : Type*}
    [m : MeasurableSpace Ω] (M : Set (@ProbabilityMeasure Ω m))
    (m₀ : MeasurableSpace Ω) (Qn : ℕ → @MarkovKernel Ω m) (Q : @MarkovKernel Ω m)
    (hQ : @IsSufficientStatisticFor Ω m M m₀ Q) (hrows : @HasRowsInClass Ω m M Q)
    (_hQn : @TendstoKernelMAE Ω m M Qn Q)
    (P : @ProbabilityMeasure Ω m) (hP : P ∈ @extremePoints Ω m M)
    (f : Ω → ℝ)
    (hlim : @HasConditionalKernelLimit Ω m ({P} : Set (@ProbabilityMeasure Ω m)) m₀ Qn f) :
    @KernelIntegralsTendstoMeanAE Ω m Qn P f := by
  classical
  let : MeasurableSpace Ω := m
  let : IsMarkovKernel Q.val := Q.property
  obtain ⟨hPM, hextreme⟩ := hP
  have hcond :=
    (sufficientStatisticFor_iff_commonConditionalKernel_provider M m₀ Q).mp hQ
  -- As in Theorem 3.1, step 4°, form the trace law of these same kernel rows.
  obtain ⟨μ, R, hlaw, hbary, hbind⟩ := exists_kernelLaw_bind M Q P (hrows P hPM)
  -- Integrating the conditional probabilities identifies its barycentre with P.
  have hRP : R = P := by
    apply Subtype.ext
    apply Measure.ext
    intro A hA
    have heval : Measurable (fun ω => Q.val ω A) := Q.val.measurable_coe hA
    have hreal : (R : Measure Ω).real A = (P : Measure Ω).real A := by
      calc
        (R : Measure Ω).real A =
            (∫⁻ ω, Q.val ω A ∂(P : Measure Ω)).toReal := by
          rw [measureReal_def, hbind, Measure.bind_apply hA Q.val.aemeasurable]
        _ = ∫ ω, (Q.val ω A).toReal ∂(P : Measure Ω) :=
          (integral_toReal heval.aemeasurable
            (ae_of_all _ (fun ω => measure_lt_top (Q.val ω) A))).symm
        _ = ∫ ω, (P : Measure Ω)[A.indicator (fun _ : Ω => (1 : ℝ)) | m₀] ω
            ∂(P : Measure Ω) := (integral_congr_ae (hcond.2 P hPM A hA).2).symm
        _ = ∫ ω, A.indicator (fun _ : Ω => (1 : ℝ)) ω ∂(P : Measure Ω) :=
          integral_condExp hcond.1
        _ = (P : Measure Ω).real A := integral_indicator_one hA
    exact (ENNReal.toReal_eq_toReal_iff'
      (measure_ne_top (R : Measure Ω) A) (measure_ne_top (P : Measure Ω) A)).mp hreal
  have hdirac : (μ : Measure M) = Measure.dirac (⟨P, hPM⟩ : M) :=
    hextreme μ (hRP ▸ hbary)
  -- Step 6° is used on one evaluation at a time, without a countable separator.
  have hprobabilities : ∀ A : Set Ω, MeasurableSet A →
      ∀ᵐ ω ∂(P : Measure Ω), (Q.val ω A).toReal = (P : Measure Ω).real A := by
    intro A hA
    let Γ : Set M := {S | (S.val : Measure Ω) A ≠ (P : Measure Ω) A}
    have hΓ : MeasurableSet Γ :=
      (measurableSet_eq_fun
        ((Measure.measurable_coe hA).comp
          (measurable_subtype_coe.comp measurable_subtype_coe)) measurable_const).compl
    have hzero : (μ : Measure M) Γ = 0 := by
      rw [hdirac, Measure.dirac_apply' _ hΓ]
      simp only [Γ, mem_ofPred_eq, ne_eq, not_true_eq_false, indicator_of_notMem,
        not_false_eq_true]
    have hnot : ∀ᵐ ω ∂(P : Measure Ω),
        ¬ ∃ S : M, S ∈ Γ ∧ kernelRow Q ω = S.val := by
      apply ae_iff.mpr
      simpa only [not_not] using (hlaw Γ hΓ).2.symm.trans hzero
    filter_upwards [hnot, hrows P hPM] with ω hω hrow
    have heq : (kernelRow Q ω : Measure Ω) A = (P : Measure Ω) A := by
      by_contra hne
      exact hω ⟨⟨kernelRow Q ω, hrow⟩, hne, rfl⟩
    exact congrArg ENNReal.toReal heq
  -- Step 1° turns these constant conditional probabilities into field triviality.
  have htrivial : IsTrivialOn P m₀ := by
    apply (trivialField_iff_constant_conditionalProbabilities_provider P m₀ hcond.1).2.mpr
    intro A hA
    exact ⟨(hcond.2 P hPM A hA).1,
      (hcond.2 P hPM A hA).2.trans (hprobabilities A hA)⟩
  -- Apply step 1° to the integrable conditional expectation and integrate its constant.
  obtain ⟨c, hc⟩ :=
    (trivialField_iff_constant_conditionalProbabilities_provider P m₀ hcond.1).1.mp
      htrivial ((P : Measure Ω)[f | m₀]) stronglyMeasurable_condExp.measurable
  have hcmean : c = ∫ ω, f ω ∂(P : Measure Ω) := by
    calc
      c = ∫ _ : Ω, c ∂(P : Measure Ω) := by
        simp only [integral_const, probReal_univ, one_smul]
      _ = ∫ ω, (P : Measure Ω)[f | m₀] ω ∂(P : Measure Ω) :=
        (integral_congr_ae hc).symm
      _ = ∫ ω, f ω ∂(P : Measure Ω) := integral_condExp hcond.1
  -- The adopted reading of §4.4 uses the supplied conditional limit at this P.
  have hlimP := hlim.2.2 P (mem_singleton P)
  refine ⟨hlim.2.1, hlimP.1, ?_⟩
  filter_upwards [hlimP.2, hc] with ω hω hcω
  exact ⟨hω.1, hcmean ▸ hcω ▸ hω.2⟩

end ExtremeDecomposition

end
