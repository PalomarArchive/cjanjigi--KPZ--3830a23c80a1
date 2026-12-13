module

public import ExtremeDecomposition.Frozen.Core.SufficientField.IsMeasurableMarkovSemigroup
public import ExtremeDecomposition.Frozen.Markov.MarkovProcess.IsMarkovTransitionFunction
public import ExtremeDecomposition.Frozen.RealTime.RealTimeMarkov.RationalTimeTransitions

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal

namespace ExtremeDecomposition

/-- The rational-time restriction of a measurable Markov semigroup satisfies the
transition law of Dynkin §9.1, using the elapsed-time form of §12.1. -/
theorem rationalTimeTransitions_isMarkovTransitionFunction_provider {E : Type*}
    [MeasurableSpace E] (p : ℝ≥0 → MarkovKernel E) (hp : IsMeasurableMarkovSemigroup p) :
    IsMarkovTransitionFunction (rationalTimeTransitions p) := by
  constructor
  · -- Each elapsed-time kernel already has probability rows.
    intro s t hst
    exact (p ⟨(t : ℝ) - (s : ℝ), (sub_pos.mpr (Rat.cast_lt.mpr hst)).le⟩).property
  · intro s t u hst htu
    -- The two successive elapsed times add to the total elapsed time.
    have hgap :
        (⟨(t : ℝ) - (s : ℝ), (sub_pos.mpr (Rat.cast_lt.mpr hst)).le⟩ : ℝ≥0) +
          ⟨(u : ℝ) - (t : ℝ), (sub_pos.mpr (Rat.cast_lt.mpr htu)).le⟩ =
        ⟨(u : ℝ) - (s : ℝ), (sub_pos.mpr (Rat.cast_lt.mpr (hst.trans htu))).le⟩ := by
      apply Subtype.ext
      change (t : ℝ) - (s : ℝ) + ((u : ℝ) - (t : ℝ)) = (u : ℝ) - (s : ℝ)
      ring
    -- The semigroup identity is precisely Chapman–Kolmogorov (9.1).
    exact (congrArg (fun v : ℝ≥0 => (p v).val) hgap).symm.trans (hp.1 _ _)

end ExtremeDecomposition

end
