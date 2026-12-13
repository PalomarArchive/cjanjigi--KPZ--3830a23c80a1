-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KH.SemiDiscreteKernel.Environment
public import PathLaws.Frozen.KH.SemiDiscreteKernel.InverseTemperature
public import PathLaws.Frozen.KH.SemiDiscreteKernel.ZBoundary
public import PathLaws.Frozen.KH.SemiDiscreteKernel.BoundaryPathDomain
import PathLaws.Polymer.SemiDiscrete.Kernel

@[expose] public section

open MeasureTheory Set

namespace PathLaws.Polymer.SemiDiscrete

theorem exists_measurable_boundary_path {Ω : Type*} [MeasurableSpace Ω]
    (B : Ω → Environment) (f : Ω → C(ℝ, ℝ)) (hB : Measurable B) (hf : Measurable f)
    (β : InverseTemperature) (n : ℤ) (hn : 0 ≤ n)
    (h : ∀ ω, boundary_path_domain (B ω) β n (f ω)) :
    ∃ F : Ω → C(ℝ, ℝ), Measurable F ∧
      ∀ ω y, F ω y = (zBoundary (B ω) β n (f ω) y (h ω y)).1 :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.Polymer.SemiDiscrete.exists_measurable_boundary_path_provider B f hB hf β n hn h
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.Polymer.SemiDiscrete

end
-- FROZEN_ANCHOR_SUFFIX_END
