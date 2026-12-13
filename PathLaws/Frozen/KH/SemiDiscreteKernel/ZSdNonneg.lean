-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KH.SemiDiscreteKernel.Environment
public import PathLaws.Frozen.KH.SemiDiscreteKernel.InverseTemperature
public import PathLaws.Frozen.KH.SemiDiscreteKernel.LevelInterval
public import PathLaws.Frozen.KH.SemiDiscreteKernel.OrderedEndpoints
public import PathLaws.Frozen.KH.SemiDiscreteKernel.ZSd
import PathLaws.Polymer.SemiDiscrete.KernelAux

@[expose] public section

open Set

namespace PathLaws.Polymer.SemiDiscrete

theorem zSd_nonneg (B : Environment) (β : InverseTemperature) (mn : LevelInterval)
    (xy : OrderedEndpoints) : 0 ≤ (zSd B β mn xy).1 :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.Polymer.SemiDiscrete.zSd_nonneg_provider B β mn xy
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.Polymer.SemiDiscrete

end
-- FROZEN_ANCHOR_SUFFIX_END
