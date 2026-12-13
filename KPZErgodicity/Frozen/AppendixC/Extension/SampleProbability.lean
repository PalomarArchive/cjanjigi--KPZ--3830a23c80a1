-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZErgodicity.Frozen.AppendixC.Extension.SampleProbabilityDefinition
public import KPZErgodicity.Frozen.AppendixC.Extension.ShiftedProbability

import KPZErgodicity.AppendixC.Provider.Extension.SampleProbability

@[expose] public section

namespace KPZErgodicity.AppendixCExtension

open MeasureTheory Filter
open scoped ENNReal Topology

/-- Companion `thm:jcont` and completeness in `sec:prob-space`: restricting
P to the derived physical-path domain, or a fixed translate, loses no mass. -/
theorem sample_probability {Ω : Type*} [MeasurableSpace Ω] (M : SHEModel Ω) :
    MeasurableSet {ω | IsRegularSample M ω} ∧ IsProbabilityMeasure (sampleProbability M) ∧
    Measure.map (Subtype.val : Sample M → Ω) (sampleProbability M) = M.probability ∧
    ∀ u, MeasurableSet {ω | IsRegularSample M (M.noiseShift u ω)} ∧
      IsProbabilityMeasure (shiftedProbability M u) ∧
      Measure.map (Subtype.val : ShiftedSample M u → Ω) (shiftedProbability M u) =
        M.probability :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZErgodicity.AppendixCExtension.sample_probability_provider M
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZErgodicity.AppendixCExtension

end
-- FROZEN_ANCHOR_SUFFIX_END
