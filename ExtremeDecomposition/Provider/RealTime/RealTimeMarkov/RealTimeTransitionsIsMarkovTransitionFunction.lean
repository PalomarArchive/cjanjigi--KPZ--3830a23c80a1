module

public import ExtremeDecomposition.Frozen.Core.SufficientField.IsMeasurableMarkovSemigroup
public import ExtremeDecomposition.Frozen.Markov.MarkovProcess.IsMarkovTransitionFunction
public import ExtremeDecomposition.Frozen.RealTime.RealTimeMarkov.RealTimeTransitions

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal

namespace ExtremeDecomposition

/-- The elapsed-time kernels of a Markov semigroup form a transition function,
as in Dynkin §§9.1 and 12.1, with Chapman–Kolmogorov given by (9.1). -/
theorem realTimeTransitions_isMarkovTransitionFunction_provider {E : Type*} [MeasurableSpace E]
    (p : ℝ≥0 → MarkovKernel E) (hp : IsMeasurableMarkovSemigroup p) :
    IsMarkovTransitionFunction (realTimeTransitions p) := by
  constructor
  · intro s t h
    -- Each elapsed-time row is already a probability kernel.
    exact (p ⟨t - s, (sub_pos.mpr h).le⟩).property
  · intro s t u hst htu
    -- The two successive nonnegative elapsed times add to the total time.
    have hgap : (⟨u - s, (sub_pos.mpr (hst.trans htu)).le⟩ : ℝ≥0) =
        ⟨t - s, (sub_pos.mpr hst).le⟩ + ⟨u - t, (sub_pos.mpr htu).le⟩ := by
      apply Subtype.ext
      exact (sub_add_sub_cancel u t s).symm.trans (add_comm (u - t) (t - s))
    -- The semigroup identity puts the later kernel on the left in (9.1).
    change (p ⟨u - s, (sub_pos.mpr (hst.trans htu)).le⟩).val = _
    rw [hgap]
    exact hp.1 _ _

end ExtremeDecomposition

end
