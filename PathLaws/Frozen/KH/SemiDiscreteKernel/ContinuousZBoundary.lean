-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KH.SemiDiscreteKernel.Environment
public import PathLaws.Frozen.KH.SemiDiscreteKernel.InverseTemperature
public import PathLaws.Frozen.KH.SemiDiscreteKernel.ZBoundary
public import PathLaws.Frozen.KH.SemiDiscreteKernel.BoundaryPathDomain
import PathLaws.Polymer.SemiDiscrete.Kernel

@[expose] public section

open Set

namespace PathLaws.Polymer.SemiDiscrete

theorem continuous_zBoundary (B : Environment) (β : InverseTemperature) (n : ℤ)
    (hn : 0 ≤ n) (f : ℝ → ℝ) (h : boundary_path_domain B β n f) :
    Continuous (fun y : ℝ => (zBoundary B β n f y (h y)).1) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.Polymer.SemiDiscrete.continuous_zBoundary_provider B β n hn f h
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.Polymer.SemiDiscrete

end
-- FROZEN_ANCHOR_SUFFIX_END
