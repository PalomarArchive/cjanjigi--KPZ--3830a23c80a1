module

public import ExtremeDecomposition.Frozen.Core.Sufficiency.MarkovKernel
public import ExtremeDecomposition.Frozen.Shift.Shift.ShiftCesaroKernel

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal

namespace ExtremeDecomposition

noncomputable def shiftCesaroKernels {Ω : Type*} [MeasurableSpace Ω]
    (T : Ω → Ω) (hT : Measurable T) : ℕ → MarkovKernel Ω :=
  fun n => shiftCesaroKernel T hT ⟨n + 1, Nat.succ_pos n⟩

end ExtremeDecomposition

end
