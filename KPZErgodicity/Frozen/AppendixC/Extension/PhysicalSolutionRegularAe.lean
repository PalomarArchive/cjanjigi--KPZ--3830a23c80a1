-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZErgodicity.Frozen.AppendixC.Extension.IsRegularSample

import KPZErgodicity.AppendixC.Provider.Extension.PhysicalSolutionRegularAe

@[expose] public section

namespace KPZErgodicity.AppendixCExtension

open MeasureTheory Filter
open scoped ENNReal Topology

/-- Companion `prop:IC`, `thm:jcont`: the literal formula has positive finite
CICM profiles and continuous CICM-valued paths on one event for all S and f. -/
theorem physical_solution_regular_ae {Ω : Type*} [MeasurableSpace Ω] (M : SHEModel Ω) :
    ∀ᵐ ω ∂M.probability, IsRegularSample M ω :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZErgodicity.AppendixCExtension.physical_solution_regular_ae_provider M
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZErgodicity.AppendixCExtension

end
-- FROZEN_ANCHOR_SUFFIX_END
