module

public import ExtremeDecomposition.Provider.Spec.Specification.SpecificationTailIsHSufficientAndAsymptoticallyHSufficient
public import ExtremeDecomposition.Provider.Gibbs.GibbsDecomposition.SpecificationGibbsStatesIsSeparableClass
public import ExtremeDecomposition.Provider.Core.Decomposition.DecompositionWithCommonKernel

@[expose] public section

open MeasureTheory Set

namespace ExtremeDecomposition

/-- Dynkin Theorems 5.1 and 3.1, (3.1)–(3.3): one tail conditional kernel
has almost surely extreme Gibbs rows and gives the unique extreme representation. -/
theorem Specification.exists_tail_decomposition_kernel_provider {L Ω : Type*}
    [PartialOrder L] [MeasurableSpace Ω] (spec : Specification L Ω)
    (hΩ : IsBSpace Ω) (hcountablyCofinal : ∃ Λn : ℕ → L, IsCofinalSequence Λn) :
    ∃ Q : MarkovKernel Ω,
      IsCommonConditionalKernel spec.gibbsStates spec.tailField Q ∧
      HasRowsInClass spec.gibbsStates Q ∧
      (∀ P ∈ spec.gibbsStates,
        ∀ᵐ ω ∂(P : Measure Ω), kernelRow Q ω ∈ extremePoints spec.gibbsStates) ∧
      ∀ P : spec.gibbsStates, ∃ μ : ProbabilityMeasure spec.gibbsStates,
        IsBarycentre spec.gibbsStates μ P.val ∧
        IsConcentratedOn μ {R : spec.gibbsStates | R.val ∈ extremePoints spec.gibbsStates} ∧
        IsKernelLaw spec.gibbsStates Q P.val μ ∧
        ∀ ν : ProbabilityMeasure spec.gibbsStates,
          IsBarycentre spec.gibbsStates ν P.val →
          IsConcentratedOn ν {R : spec.gibbsStates | R.val ∈ extremePoints spec.gibbsStates} →
          ν = μ :=
by
  -- Theorem 5.1 supplies a tail conditional kernel whose rows are Gibbs states.
  obtain ⟨Q, hcond, hrows⟩ :=
    (spec.tail_isHSufficient_and_asymptoticallyHSufficient_provider hΩ hcountablyCofinal).1
  have hsep := spec.gibbsStates_isSeparableClass_provider hΩ
  -- Apply Theorem 3.1 to this same kernel, retaining its row-law formula (3.3).
  obtain ⟨hmeas, _, hrepr, _⟩ :=
    decomposition_with_common_kernel_provider spec.gibbsStates spec.tailField Q hsep hcond hrows
  refine ⟨Q, hcond, hrows, ?_, hrepr⟩
  intro P hP
  obtain ⟨μ, _, hconc, hlaw, _⟩ := hrepr ⟨P, hP⟩
  -- Pull concentration back through (3.3) to obtain extreme rows almost surely.
  have hmass : (μ : Measure spec.gibbsStates)
      {R : spec.gibbsStates | R.val ∈ extremePoints spec.gibbsStates} = 1 :=
    (prob_compl_eq_zero_iff hmeas).1 (ae_iff.1 hconc)
  obtain ⟨hnull, heq⟩ := hlaw _ hmeas
  have hpull := (mem_ae_iff_prob_eq_one₀ hnull).2 (heq ▸ hmass)
  filter_upwards [hpull] with ω hω
  obtain ⟨R, hR, hrow⟩ := hω
  exact hrow ▸ hR

end ExtremeDecomposition

end
