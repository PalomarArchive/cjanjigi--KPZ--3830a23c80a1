module

public import PathLaws.Frozen.BI.P11SimpleIntegral.TimeProbabilityMeasure
public import PathLaws.Frozen.BI.P7OccupationExponential.OccupationTimeMeasure
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import PathLaws.Frozen.KH.StochasticDeterministicKernel.DeterministicKernelInput

@[expose] public section

open MeasureTheory
open scoped NNReal

namespace PathLaws.StochasticIntegral

def deterministic_kernel_l2
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {T : ℝ≥0}
    (K : ℝ → ℝ → ℝ) (H : ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (a b : Set.Iic T) : Prop :=
  MemLp (fun z : Set.Iic T × (ℝ≥0 × Ω) =>
    deterministicKernelInput K H a z.1 z.2.1 z.2.2) 2
    (((occupationTimeMeasure T).restrict (Set.Ioc a b)).prod
      (timeProbabilityMeasure T P))

end PathLaws.StochasticIntegral

end
