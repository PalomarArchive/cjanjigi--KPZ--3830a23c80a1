-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KH.SemiDiscreteKernel.Environment
public import PathLaws.Frozen.KH.SemiDiscreteKernel.InverseTemperature
public import PathLaws.Frozen.KH.SemiDiscreteKernel.ZSd
import PathLaws.Polymer.SemiDiscrete.KernelAux

@[expose] public section

open Set

namespace PathLaws.Polymer.SemiDiscrete

theorem zSd_same_endpoint (B : Environment) (β : InverseTemperature)
    (m n : ℤ) (hmn : m < n) (x : ℝ) :
    (zSd B β ⟨(m, n), hmn.le⟩ ⟨(x, x), le_rfl⟩).1 = 0 :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.Polymer.SemiDiscrete.zSd_same_endpoint_provider B β m n hmn x
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.Polymer.SemiDiscrete

end
-- FROZEN_ANCHOR_SUFFIX_END
