module

public import PathLaws.Frozen.BI.P11SimpleIntegral.TimeProbabilityMeasure
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import PathLaws.Frozen.KH.StochasticDeterministicKernel.DeterministicKernelInput

@[expose] public section

open MeasureTheory
open scoped NNReal

namespace PathLaws.StochasticIntegral

def predictable_l2_on
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {T : ℝ≥0}
    (H : ℝ≥0 → Ω → ℝ) (P : Measure Ω) (a b : Set.Iic T) : Prop :=
  MemLp (fun z : ℝ≥0 × Ω =>
    deterministicKernelInput (fun _ _ => 1) H a b z.1 z.2) 2
    (timeProbabilityMeasure T P)

end PathLaws.StochasticIntegral

end
