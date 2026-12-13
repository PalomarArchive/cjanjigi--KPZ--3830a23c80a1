-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KH.SemiDiscreteKernel.Environment
public import PathLaws.Frozen.KH.SemiDiscreteKernel.InverseTemperature
public import PathLaws.Frozen.KH.SemiDiscreteKernel.BoundaryPathDomain
public import PathLaws.Frozen.KH.SemiDiscreteKernel.ExponentialLeftBound
public import PathLaws.Frozen.KH.SemiDiscreteKernel.SublinearLeft
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
import PathLaws.Polymer.SemiDiscrete.BoundaryAux

@[expose] public section

open MeasureTheory Set

namespace PathLaws.Polymer.SemiDiscrete

theorem boundary_path_domain_of_exponential_left_bound (B : Environment)
    (β : InverseTemperature) (n : ℤ) (hn : 0 ≤ n) (f : ℝ → ℝ)
    (hB : sublinear_left B ⟨(0, n), hn⟩) (hf : LocallyIntegrable f volume)
    (htail : exponential_left_bound f) : boundary_path_domain B β n f :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.Polymer.SemiDiscrete.boundary_path_domain_of_exponential_left_bound_provider B β n hn f hB hf htail
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.Polymer.SemiDiscrete

end
-- FROZEN_ANCHOR_SUFFIX_END
