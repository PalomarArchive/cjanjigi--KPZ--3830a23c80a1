-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZErgodicity.Frozen.AppendixC.Extension.SHEModel

import KPZErgodicity.AppendixC.Provider.Extension.GreenShiftCovariance

@[expose] public section

namespace KPZErgodicity.AppendixCExtension

open MeasureTheory Filter
open scoped ENNReal Topology

/-- `eq:cov.shift`: one event per fixed shift, common to all endpoints (D11--D12). -/
theorem green_shift_covariance {Ω : Type*} [MeasurableSpace Ω] (M : SHEModel Ω) (u : ℝ) :
    ∀ᵐ ω ∂M.probability, ∀ (s x t y : ℝ) (h : s < t),
      GreensCDRP.greenFunction (M.green (M.noiseShift u ω)) 1 s x t y h =
        GreensCDRP.greenFunction (M.green ω) 1 (s + u) x (t + u) y (by linarith) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZErgodicity.AppendixCExtension.green_shift_covariance_provider M u
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZErgodicity.AppendixCExtension

end
-- FROZEN_ANCHOR_SUFFIX_END
