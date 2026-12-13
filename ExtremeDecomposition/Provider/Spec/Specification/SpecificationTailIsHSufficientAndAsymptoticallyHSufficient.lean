module

public import ExtremeDecomposition.Frozen.Core.Sufficiency.IsHSufficient
public import ExtremeDecomposition.Frozen.Limits.AsymptoticSufficiency.IsAsymptoticallyHSufficient
public import ExtremeDecomposition.Frozen.Spec.Specification.SpecificationGibbsStates
public import ExtremeDecomposition.Provider.Spec.Specification.ExistsMonotoneCofinalSequence
public import ExtremeDecomposition.Provider.Spec.Specification.IsGibbsStateIffCofinalIsInvariantMeasure
public import ExtremeDecomposition.Provider.Spec.Specification.SpecificationTendstoCondExpTailField
public import ExtremeDecomposition.Provider.Limits.AsymptoticSufficiency.ExistsSufficientKernelOfConditionalLimits
public import ExtremeDecomposition.Provider.Limits.SupportSystem.IsBSpaceCountablyGenerated
public import ExtremeDecomposition.Provider.Core.KernelInvariance.SufficientStatisticForIffCommonConditionalKernel
public import ExtremeDecomposition.Proofs.ConditionalInvariantRows
public import ExtremeDecomposition.Proofs.AveragingInvariantFieldAux

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal ProbabilityTheory

namespace ExtremeDecomposition

/-- Dynkin Theorem 5.1: the tail field is H-sufficient for Gibbs states, and
the kernels along every monotone cofinal sequence are asymptotically H-sufficient
(with the corrections DY-E09 and DY-E34). -/
theorem Specification.tail_isHSufficient_and_asymptoticallyHSufficient_provider
    {L Ω : Type*} [PartialOrder L] [MeasurableSpace Ω] (spec : Specification L Ω)
    (hΩ : IsBSpace Ω) (hcountablyCofinal : ∃ Λn : ℕ → L, IsCofinalSequence Λn) :
    IsHSufficient spec.gibbsStates spec.tailField ∧
      ∀ Λn : ℕ → L, Monotone Λn → IsCofinalSequence Λn →
        IsAsymptoticallyHSufficient spec.gibbsStates (fun n => spec.kernel (Λn n)) := by
  -- The raw tail lies in every specification field and hence in the ambient field.
  have htail_le (Λ : L) : spec.tailField ≤ spec.field Λ := iInf_le spec.field Λ
  obtain ⟨Λn₀, hcofinal₀⟩ := hcountablyCofinal
  have hfield : spec.tailField ≤ (inferInstance : MeasurableSpace Ω) :=
    (htail_le (Λn₀ 0)).trans (spec.field_le (Λn₀ 0))
  have hlimit (Λn : ℕ → L) (hmonotone : Monotone Λn)
      (hcofinal : IsCofinalSequence Λn) :
      ∃ Q : MarkovKernel Ω,
        IsSufficientStatisticFor spec.gibbsStates spec.tailField Q ∧
        HasRowsInClass spec.gibbsStates Q ∧
        TendstoKernelMAE spec.gibbsStates (fun n => spec.kernel (Λn n)) Q := by
    -- Combine the Gibbs conditional equation (5.1) with the reverse limit (5.2).
    have hlim : ∀ f : Ω → ℝ, IsBoundedMeasurable (inferInstance : MeasurableSpace Ω) f →
        HasConditionalKernelLimit spec.gibbsStates spec.tailField
          (fun n => spec.kernel (Λn n)) f := by
      intro f hf
      refine ⟨hfield, hf.1, ?_⟩
      intro P hP
      have hfint : Integrable f (P : Measure Ω) := hf.integrable _
      have hlocal (n : ℕ) : (P : Measure Ω)[f | spec.field (Λn n)] =ᵐ[(P : Measure Ω)]
          (fun ω => ∫ x, f x ∂((spec.kernel (Λn n)).val ω)) := by
        obtain ⟨Pf, hPf, _, hce⟩ := hP f hf (Λn n)
        filter_upwards [hce] with ω hω
        exact hω.trans (hPf ω).2
      refine ⟨hfint, ?_⟩
      filter_upwards [ae_all_iff.2 hlocal,
        spec.tendsto_condExp_tailField_provider Λn hmonotone hcofinal P f hfint]
        with ω hlocalω hlimω
      refine ⟨?_, hlimω.congr (fun n => hlocalω n)⟩
      intro n
      let : IsMarkovKernel (spec.kernel (Λn n)).val := (spec.kernel (Λn n)).property
      exact hf.integrable _
    -- Lemma 4.1 constructs one sufficient kernel with the required convergence.
    obtain ⟨Q, hQstat, hQlim⟩ := exists_sufficient_kernel_of_conditional_limits_provider
      spec.gibbsStates spec.tailField (fun n => spec.kernel (Λn n)) hΩ hfield hlim
    -- The tower identity in Theorem 5.1 proves (3.19) at each cofinal index.
    have hpres (P : ProbabilityMeasure Ω) (hP : P ∈ spec.gibbsStates) (n : ℕ) :
        PreservesConditionalExpectations spec.tailField P (spec.kernel (Λn n)) := by
      refine ⟨hfield, ?_⟩
      intro f hf
      obtain ⟨Pf, hPf, hfint, hce⟩ := hP f hf (Λn n)
      have hPfint : Integrable Pf (P : Measure Ω) := integrable_condExp.congr hce
      refine ⟨Pf, hPf, hfint, hPfint, ?_⟩
      exact (condExp_condExp_of_le (htail_le (Λn n)) (spec.field_le (Λn n))).symm.trans
        (condExp_congr_ae hce)
    -- Apply (3.23) to this same Q, then intersect the countably many full events.
    let : MeasurableSpace.CountablyGenerated Ω := hΩ.countablyGenerated_provider
    have hrows : HasRowsInClass spec.gibbsStates Q := by
      intro P hP
      have hall := ae_all_iff.2 (fun n =>
        ae_invariant_rows_of_preservesConditionalExpectations
          spec.gibbsStates spec.tailField Q (spec.kernel (Λn n))
          hQstat P hP (hpres P hP n))
      filter_upwards [hall] with ω hω
      exact (isGibbsState_iff_cofinal_isInvariantMeasure_provider spec Λn hcofinal
        (kernelRow Q ω)).2 hω
    exact ⟨Q, hQstat, hrows, hQlim⟩
  constructor
  · -- Directedness supplies a monotone cofinal sequence for the field assertion.
    obtain ⟨Γn, hmonotone, hcofinal⟩ :=
      exists_monotone_cofinalSequence_provider spec.directed Λn₀ hcofinal₀
    obtain ⟨Q, hQstat, hrows, _⟩ := hlimit Γn hmonotone hcofinal
    exact ⟨Q, (sufficientStatisticFor_iff_commonConditionalKernel_provider _ _ Q).1 hQstat,
      hrows⟩
  · -- Keep the same limiting kernel for sufficiency, row membership and convergence.
    intro Λn hmonotone hcofinal
    obtain ⟨Q, hQstat, hrows, hQlim⟩ := hlimit Λn hmonotone hcofinal
    exact ⟨Q, ⟨⟨spec.tailField, hQstat⟩, hrows⟩, hQlim⟩

end ExtremeDecomposition

end
