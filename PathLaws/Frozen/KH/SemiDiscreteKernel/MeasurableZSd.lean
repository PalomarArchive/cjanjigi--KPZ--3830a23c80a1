-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KH.SemiDiscreteKernel.Environment
public import PathLaws.Frozen.KH.SemiDiscreteKernel.InverseTemperature
public import PathLaws.Frozen.KH.SemiDiscreteKernel.LevelInterval
public import PathLaws.Frozen.KH.SemiDiscreteKernel.OrderedEndpoints
public import PathLaws.Frozen.KH.SemiDiscreteKernel.ZSd
import PathLaws.Polymer.SemiDiscrete.KernelAux

@[expose] public section

open MeasureTheory Set

namespace PathLaws.Polymer.SemiDiscrete

theorem measurable_zSd (mn : LevelInterval) :
    Measurable (fun q : Environment × InverseTemperature × OrderedEndpoints =>
      (zSd q.1 q.2.1 mn q.2.2).1) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.Polymer.SemiDiscrete.measurable_zSd_provider mn
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.Polymer.SemiDiscrete

end
-- FROZEN_ANCHOR_SUFFIX_END
