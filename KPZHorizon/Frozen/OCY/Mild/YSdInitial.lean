-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZHorizon.Frozen.OCY.Mild.YSd
import KPZHorizon.Provider.OCY.Mild.YSdInitial

@[expose] public section

open PathLaws.Polymer.SemiDiscrete

namespace KPZHorizon

theorem ySd_initial (B : Environment) (γ : InverseTemperature)
    (mn : LevelInterval) (x : ℝ) :
    ySd B γ mn ⟨(x, x), le_rfl⟩ = if mn.1.2 = mn.1.1 then 1 else 0 :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZHorizon.ySd_initial_provider B γ mn x
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZHorizon

end
-- FROZEN_ANCHOR_SUFFIX_END
