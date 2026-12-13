module

public import ExtremeDecomposition.Frozen.Core.KernelInvariance.IsHSufficientStatistic
public import ExtremeDecomposition.Frozen.Core.Sufficiency.IsHSufficient
public import ExtremeDecomposition.Provider.Markov.MarkovProcess.ExistsMarkovSpecification
public import ExtremeDecomposition.Provider.Spec.Specification.IsGibbsStateIffForallIsInvariantMeasure

/-!
The included lower endpoint in Dynkin Theorem 9.1: conditioning at the first
time is the splicing kernel, and its rows are Markov laws.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal ProbabilityTheory

namespace ExtremeDecomposition

/-- Dynkin Theorem 9.1, (9.5): at a least time, the splicing kernel is an
H-sufficient statistic and the initial coordinate generates its sufficient field. -/
theorem markov_includedEndpoint_hsufficient_provider {S : Type*} [LinearOrder S] [Countable S]
    {E : S → Type*} [∀ s, MeasurableSpace (E s)] [∀ s, StandardBorelSpace (E s)]
    (p : TransitionKernels E) (hp : IsMarkovTransitionFunction p)
    (r : S) (hr : IsLeast Set.univ r) :
    ∃ piR : MarkovKernel (ProcessPath E), IsSplicingKernel p r piR ∧
      IsHSufficientStatistic (markovLaws p) piR ∧
      IsSufficientStatisticFor (markovLaws p)
        (MeasurableSpace.comap (processCoordinate r) inferInstance) piR ∧
      IsHSufficient (markovLaws p) (MeasurableSpace.comap (processCoordinate r) inferInstance) := by
  obtain ⟨spec, hspec, hclass⟩ := exists_markovSpecification_provider p hp
  -- At the least time, the past contains just the initial coordinate.
  have hpast : pastLE E r =
      MeasurableSpace.comap (processCoordinate r) inferInstance := by
    apply le_antisymm
    · refine iSup_le fun t => ?_
      have ht : t.val = r := le_antisymm t.property (hr.2 (mem_univ t.val))
      rw [ht]
    · exact le_iSup (fun t : Iic r => MeasurableSpace.comap
        (processCoordinate t.val) inferInstance) ⟨r, le_rfl⟩
  -- Reuse the past/future factorization in (9.5) from the splicing conditional law.
  have hcommon : IsCommonConditionalKernel (markovLaws p) (pastLE E r)
      (spec.kernel r) := by
    refine ⟨(hspec r).1 ▸ spec.field_le r, ?_⟩
    intro P hP A hA
    have hsingle := (markovLaws_iff_splicing_statistics p hp
      (fun s => spec.kernel s) (fun s => (hspec s).2) P).mp hP r
    exact ((sufficientStatisticFor_iff_commonConditionalKernel_provider _ _ _).mp
      hsingle).2 P (Set.mem_singleton P) A hA
  have hstat : IsSufficientStatisticFor (markovLaws p)
      (MeasurableSpace.comap (processCoordinate r) inferInstance) (spec.kernel r) := by
    rw [← hpast]
    exact (sufficientStatisticFor_iff_commonConditionalKernel_provider _ _ _).mpr hcommon
  -- Absorption fixes each initial splicing row under every later splicing kernel.
  have hrow (ω : ProcessPath E) : kernelRow (spec.kernel r) ω ∈ markovLaws p := by
    rw [hclass]
    apply (isGibbsState_iff_forall_isInvariantMeasure_provider spec _).mpr
    intro s A hA
    refine ⟨(spec.kernel s).val.measurable_coe hA, ?_⟩
    have habsorb := spec.absorption s r (hr.2 (mem_univ s))
    change (spec.kernel r).val ω A = ∫⁻ z, (spec.kernel s).val z A ∂(spec.kernel r).val ω
    rw [← Kernel.comp_apply' (spec.kernel s).val (spec.kernel r).val ω hA, habsorb]
  -- Pointwise row membership gives both H-sufficiency assertions for this same kernel.
  have hrows : HasRowsInClass (markovLaws p) (spec.kernel r) :=
    fun P _ => ae_of_all (P : Measure _) hrow
  refine ⟨spec.kernel r, (hspec r).2, ⟨?_, hrows⟩, hstat, ?_⟩
  · exact ⟨_, hstat⟩
  · exact ⟨spec.kernel r, hpast ▸ hcommon, hrows⟩

end ExtremeDecomposition

end
