module

public import GreensCDRP.Frozen.Assumptions.CICM
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

@[expose] public section

namespace KPZErgodicity.AppendixCExtension

open MeasureTheory Filter
open scoped ENNReal Topology

/-- `CICM`: positive continuous densities with every Gaussian-weight mass finite. -/
abbrev Profile := ↥GreensCDRP.cicm

end KPZErgodicity.AppendixCExtension

end
