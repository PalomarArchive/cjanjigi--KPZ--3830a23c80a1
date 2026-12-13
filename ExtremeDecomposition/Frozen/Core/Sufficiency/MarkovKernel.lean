module

public import Mathlib.Probability.Kernel.Basic

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace ExtremeDecomposition

abbrev MarkovKernel (Ω : Type*) [m : MeasurableSpace Ω] :=
  {Q : ProbabilityTheory.Kernel Ω Ω // ProbabilityTheory.IsMarkovKernel Q}

end ExtremeDecomposition

end
