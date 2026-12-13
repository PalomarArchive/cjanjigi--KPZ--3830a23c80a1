-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZErgodicity.Frozen.AppendixC.Extension.IsExtension
public import KPZErgodicity.Frozen.AppendixC.Extension.IsErgodicInitial
public import KPZErgodicity.Frozen.AppendixC.Extension.IsShiftErgodic

import KPZErgodicity.AppendixC.Provider.Extension.ExtensionErgodic

@[expose] public section

namespace KPZErgodicity.AppendixCExtension

open MeasureTheory Filter
open scoped ENNReal Topology

/-- `pr:bfP3(b)`: ergodicity of the initial state law transfers to its joint extension. -/
theorem extension_ergodic {Ω : Type*} [MeasurableSpace Ω] (M : SHEModel Ω) (P : Measure State) [IsProbabilityMeasure P]
    (hP : is_ergodic_initial M P) (Q : Measure Gamma) (hQ : IsExtension M P Q) :
    is_shift_ergodic Q :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZErgodicity.AppendixCExtension.extension_ergodic_provider M P hP Q hQ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZErgodicity.AppendixCExtension

end
-- FROZEN_ANCHOR_SUFFIX_END
