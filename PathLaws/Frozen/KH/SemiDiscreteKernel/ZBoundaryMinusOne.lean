-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KH.SemiDiscreteKernel.Environment
public import PathLaws.Frozen.KH.SemiDiscreteKernel.InverseTemperature
public import PathLaws.Frozen.KH.SemiDiscreteKernel.BoundaryDomain
public import PathLaws.Frozen.KH.SemiDiscreteKernel.ZBoundary
import PathLaws.Polymer.SemiDiscrete.Kernel

@[expose] public section

open Set

namespace PathLaws.Polymer.SemiDiscrete

theorem zBoundary_minus_one (B : Environment) (β : InverseTemperature)
    (f : ℝ → ℝ) (y : ℝ) (h : boundary_domain B β (-1) f y) :
    (zBoundary B β (-1) f y h).1 = f y :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.Polymer.SemiDiscrete.zBoundary_minus_one_provider B β f y h
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.Polymer.SemiDiscrete

end
-- FROZEN_ANCHOR_SUFFIX_END
