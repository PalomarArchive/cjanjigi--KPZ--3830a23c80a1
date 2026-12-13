-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZErgodicity.Frozen.AppendixC.Extension.ThetaS
public import KPZErgodicity.Frozen.AppendixC.Extension.Sols
public import KPZErgodicity.Frozen.AppendixC.Extension.JointS

import KPZErgodicity.AppendixC.Provider.Extension.ShiftedRestart

@[expose] public section

namespace KPZErgodicity.AppendixCExtension

open MeasureTheory Filter
open scoped ENNReal Topology

/-- `b403-old`: for each fixed positive shift, both physical-path domains
have full probability and the shifted cocycle restarts from the evolved state. -/
theorem shifted_restart {Ω : Type*} [MeasurableSpace Ω] (M : SHEModel Ω) (S τ : ℝ) (hτ : 0 < τ) :
    ∀ᵐ ω ∂M.probability, ∃ h : IsRegularSample M ω,
      ∃ h' : IsRegularSample M (M.noiseShift τ ω), ∀ f : State,
      (thetaS S τ hτ.le (jointS M S (⟨ω, h⟩, f))).2 =
        bS M S ⟨M.noiseShift τ ω, h'⟩
          (sols M S ⟨S + τ, le_add_of_nonneg_right hτ.le⟩ ⟨ω, h⟩ f) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZErgodicity.AppendixCExtension.shifted_restart_provider M S τ hτ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZErgodicity.AppendixCExtension

end
-- FROZEN_ANCHOR_SUFFIX_END
