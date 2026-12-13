module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import ExtremeDecomposition.Frozen.Core.KernelInvariance.IsSufficientStatistic
public import ExtremeDecomposition.Frozen.Core.KernelInvariance.AreMEquivalentOperators

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace ExtremeDecomposition

/-- Dynkin §3.3: an M-equivalent operator retains the same sufficient field. -/
theorem IsSufficientStatistic.of_equivalentOperator_provider {Ω : Type*} [m : MeasurableSpace Ω]
    (M : Set (@ProbabilityMeasure Ω m)) (Q Q' : @MarkovKernel Ω m)
    (h : @IsSufficientStatistic Ω m M Q) (heq : @AreMEquivalentOperators Ω m M Q Q') :
    @IsSufficientStatistic Ω m M Q' := by
  -- Keep the sufficient field and fix a bounded measurable test.
  obtain ⟨m₀, hm₀, hcond⟩ := h
  refine ⟨m₀, hm₀, ?_⟩
  intro f hf
  obtain ⟨Qf, hQf, hCE⟩ := hcond f hf
  obtain ⟨Rf, Q'f, hRf, hQ'f, hoperator⟩ := heq f hf
  -- Both witnesses for Q's action are the same row integral.
  have hsame : Qf = Rf := by
    funext ω
    exact (hQf ω).2.trans (hRf ω).2.symm
  -- Replace Q's action by the equivalent action under each law in M.
  refine ⟨Q'f, hQ'f, ?_⟩
  intro P hP
  have hconditional := hCE P hP
  have hequivalent : Qf =ᵐ[(P : @Measure Ω m)] Q'f := by
    rw [hsame]
    exact hoperator P hP
  exact ⟨hconditional.1, hconditional.2.trans hequivalent⟩

end ExtremeDecomposition

end
