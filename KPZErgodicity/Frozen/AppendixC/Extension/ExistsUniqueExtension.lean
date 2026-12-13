-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZErgodicity.Frozen.AppendixC.Extension.RestrictST
public import KPZErgodicity.Frozen.AppendixC.Extension.IsExtension
public import KPZErgodicity.Frozen.AppendixC.Extension.IsInvariantInitial
public import KPZErgodicity.Frozen.AppendixC.Extension.IsShiftInvariant

import KPZErgodicity.AppendixC.Provider.Extension.ExistsUniqueExtension

@[expose] public section

namespace KPZErgodicity.AppendixCExtension

open MeasureTheory Filter
open scoped ENNReal Topology

/-- `pr:bfP3(a)`: projection consistency, unique probability extension and
invariance under every real shift, with the extension characterization named. -/
theorem exists_unique_extension {Ω : Type*} [MeasurableSpace Ω] (M : SHEModel Ω) (P : Measure State) [IsProbabilityMeasure P]
    (hP : is_invariant_initial M P) :
    (∀ S T : ℝ, ∀ h : S < T, Measure.map (restrictST h.le) (pS M P S) = pS M P T) ∧
    (∃! Q : Measure Gamma, IsExtension M P Q) ∧
    ∀ Q : Measure Gamma, IsExtension M P Q → is_shift_invariant Q :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZErgodicity.AppendixCExtension.exists_unique_extension_provider M P hP
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZErgodicity.AppendixCExtension

end
-- FROZEN_ANCHOR_SUFFIX_END
