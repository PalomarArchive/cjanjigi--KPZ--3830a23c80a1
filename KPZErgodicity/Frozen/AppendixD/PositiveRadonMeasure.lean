module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Topology.ContinuousMap.CompactlySupported

@[expose] public section

namespace KPZErgodicity.AppendixD

open MeasureTheory TopologicalSpace
open scoped CompactlySupported ENNReal NNReal Topology

/-- `M₊(ℝ)` in `sec:quotient`: positive Borel measures finite on compact sets.
On the real line these measures are Radon; zero is included. -/
abbrev PositiveRadonMeasure := {μ : Measure ℝ // IsFiniteMeasureOnCompacts μ}

end KPZErgodicity.AppendixD

end
