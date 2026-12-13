module

public import KPZErgodicity.Frozen.AppendixC.Extension.ShiftedSample

@[expose] public section

namespace KPZErgodicity.AppendixCExtension

open MeasureTheory Filter
open scoped ENNReal Topology

/-- `b419`: the analogous pullback for a fixed shifted future field. -/
noncomputable def shiftedProbability {Ω : Type*} [MeasurableSpace Ω] (M : SHEModel Ω) (u : ℝ) : Measure (ShiftedSample M u) :=
  M.probability.comap Subtype.val

end KPZErgodicity.AppendixCExtension

end
