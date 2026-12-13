module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Kernel.Basic

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal

namespace ExtremeDecomposition

abbrev TransitionKernels {S : Type*} [LinearOrder S] (E : S → Type*)
    [∀ s, MeasurableSpace (E s)] := ∀ s t : S, s < t → Kernel (E s) (E t)

end ExtremeDecomposition

end
