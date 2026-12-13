module

public import KPZErgodicity.Frozen.AppendixC.InitialData.InitialDataClass
public import KPZErgodicity.Frozen.AppendixC.InitialData.StationaryDatum
public import KPZErgodicity.Frozen.AppendixC.InitialData.G1
public import KPZErgodicity.Frozen.AppendixC.InitialData.G2
public import KPZErgodicity.Frozen.AppendixC.InitialData.G3
public import GreensCDRP.Frozen.Assumptions.ICM
public import Mathlib.MeasureTheory.Measure.WithDensity

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter

def locally_bounded_above_log (g : ℝ → AppendixC.PositiveReal) : Prop :=
  ∀ K : Set ℝ, IsCompact K → ∃ M : ℝ, ∀ x ∈ K, Real.log (g x : ℝ) ≤ M

end KPZErgodicity

end
