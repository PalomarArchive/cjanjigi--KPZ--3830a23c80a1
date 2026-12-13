-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZErgodicity.Frozen.AppendixC.Extension.RestrictST
public import KPZErgodicity.Frozen.AppendixC.Extension.Sols
public import KPZErgodicity.Frozen.AppendixC.Extension.JointS

import KPZErgodicity.AppendixC.Provider.Extension.Restart

@[expose] public section

namespace KPZErgodicity.AppendixCExtension

open MeasureTheory Filter
open scoped ENNReal Topology

/-- `b400`: almost surely the physical-path guards hold and restart at T
preserves the cocycle, including either evaluation at T. -/
theorem restart {Ω : Type*} [MeasurableSpace Ω] (M : SHEModel Ω) (S T : ℝ) (hST : S < T) :
    ∀ᵐ ω ∂M.probability, ∃ h : IsRegularSample M ω, ∀ f : State,
      (restrictST hST.le (jointS M S (⟨ω, h⟩, f))).2 =
        bS M T ⟨ω, h⟩ (sols M S ⟨T, hST.le⟩ ⟨ω, h⟩ f) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZErgodicity.AppendixCExtension.restart_provider M S T hST
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZErgodicity.AppendixCExtension

end
-- FROZEN_ANCHOR_SUFFIX_END
