-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZErgodicity.Frozen.AppendixC.Extension.ShiftSample
public import KPZErgodicity.Frozen.AppendixC.Extension.Sols
public import KPZErgodicity.Frozen.AppendixC.Extension.JointS

import KPZErgodicity.AppendixC.Provider.Extension.ReadoutsMeasurable

@[expose] public section

namespace KPZErgodicity.AppendixCExtension

open MeasureTheory Filter
open scoped ENNReal Topology

/-- Companion `thm:rnreg`, `thm:jcont`, `lem:uniq`: the guarded state and joint
path readouts are measurable; this excludes undefined branches of pushforward. -/
theorem readouts_measurable {Ω : Type*} [MeasurableSpace Ω] (M : SHEModel Ω) :
    (∀ S, Measurable (jointS M S) ∧ ∀ t : Set.Ici S,
      Measurable (fun z : Sample M × State => sols M S t z.1 z.2)) ∧
    ∀ u, Measurable (shiftSample M u) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZErgodicity.AppendixCExtension.readouts_measurable_provider M
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZErgodicity.AppendixCExtension

end
-- FROZEN_ANCHOR_SUFFIX_END
