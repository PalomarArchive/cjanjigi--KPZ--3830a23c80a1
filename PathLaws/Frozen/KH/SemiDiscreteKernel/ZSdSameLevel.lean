-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KH.SemiDiscreteKernel.Environment
public import PathLaws.Frozen.KH.SemiDiscreteKernel.InverseTemperature
public import PathLaws.Frozen.KH.SemiDiscreteKernel.OrderedEndpoints
public import PathLaws.Frozen.KH.SemiDiscreteKernel.ZSd
public import Mathlib.Analysis.SpecialFunctions.Exp
import PathLaws.Polymer.SemiDiscrete.KernelAux

@[expose] public section

open Set

namespace PathLaws.Polymer.SemiDiscrete

theorem zSd_same_level (B : Environment) (β : InverseTemperature) (m : ℤ)
    (xy : OrderedEndpoints) :
    (zSd B β ⟨(m, m), le_rfl⟩ xy).1 =
      Real.exp (β.1 * (B m xy.1.2 - B m xy.1.1)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.Polymer.SemiDiscrete.zSd_same_level_provider B β m xy
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.Polymer.SemiDiscrete

end
-- FROZEN_ANCHOR_SUFFIX_END
