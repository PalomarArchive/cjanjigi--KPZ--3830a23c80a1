-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KH.SemiDiscreteKernel.Environment
public import PathLaws.Frozen.KH.SemiDiscreteKernel.InverseTemperature
public import PathLaws.Frozen.KH.SemiDiscreteKernel.LevelInterval
public import PathLaws.Frozen.KH.SemiDiscreteKernel.OrderedEndpoints
public import PathLaws.Frozen.KH.SemiDiscreteKernel.ZSd
import PathLaws.Polymer.SemiDiscrete.Kernel

@[expose] public section

open Set

namespace PathLaws.Polymer.SemiDiscrete

theorem continuous_zSd (mn : LevelInterval) :
    Continuous (fun q : Environment × InverseTemperature × OrderedEndpoints =>
      (zSd q.1 q.2.1 mn q.2.2).1) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.Polymer.SemiDiscrete.continuous_zSd_provider mn
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.Polymer.SemiDiscrete

end
-- FROZEN_ANCHOR_SUFFIX_END
