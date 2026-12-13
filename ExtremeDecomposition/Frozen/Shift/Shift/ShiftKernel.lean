module

public import Mathlib.Probability.Kernel.Basic
public import ExtremeDecomposition.Frozen.Core.Sufficiency.MarkovKernel

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal

namespace ExtremeDecomposition

noncomputable def shiftKernel {Ω : Type*} [MeasurableSpace Ω]
    (T : Ω → Ω) (hT : Measurable T) : MarkovKernel Ω :=
  ⟨Kernel.deterministic T hT, inferInstance⟩

end ExtremeDecomposition

end
