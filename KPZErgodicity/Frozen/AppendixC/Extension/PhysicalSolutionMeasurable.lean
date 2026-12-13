-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZErgodicity.Frozen.AppendixC.Extension.PhysicalSolution

import KPZErgodicity.AppendixC.Provider.Extension.PhysicalSolutionMeasurable

@[expose] public section

namespace KPZErgodicity.AppendixCExtension

open MeasureTheory Filter
open scoped ENNReal Topology

/-- Companion `thm:rnreg`, `lem:uniq`: joint measurability of the literal
extended solution, including the initial-time branch. -/
theorem physical_solution_measurable {Ω : Type*} [MeasurableSpace Ω] (M : SHEModel Ω) (S : ℝ) :
    Measurable (fun z : Ω × Profile × Set.Ici S × ℝ =>
      physicalSolution M S z.2.2.1 z.1 z.2.1 z.2.2.2) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZErgodicity.AppendixCExtension.physical_solution_measurable_provider M S
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZErgodicity.AppendixCExtension

end
-- FROZEN_ANCHOR_SUFFIX_END
