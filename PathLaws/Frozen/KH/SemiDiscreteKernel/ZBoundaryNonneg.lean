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

theorem zBoundary_nonneg (B : Environment) (β : InverseTemperature) (n : ℤ)
    (f : ℝ → ℝ) (y : ℝ) (h : boundary_domain B β n f y)
    (hf : ∀ x : ℝ, 0 ≤ f x) : 0 ≤ (zBoundary B β n f y h).1 :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.Polymer.SemiDiscrete.zBoundary_nonneg_provider B β n f y h hf
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.Polymer.SemiDiscrete

end
-- FROZEN_ANCHOR_SUFFIX_END
