-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KH.SemiDiscreteKernel.Environment
public import PathLaws.Frozen.KH.SemiDiscreteKernel.InverseTemperature
public import PathLaws.Frozen.KH.SemiDiscreteKernel.BoundaryDomain
public import PathLaws.Frozen.KH.SemiDiscreteKernel.ZBoundary
import PathLaws.Polymer.SemiDiscrete.Kernel

@[expose] public section

open MeasureTheory Set

namespace PathLaws.Polymer.SemiDiscrete

theorem measurable_zBoundary (β : InverseTemperature) (n : ℤ) :
    Measurable (fun q : {q : Environment × C(ℝ, ℝ) × ℝ //
      boundary_domain q.1 β n q.2.1 q.2.2} =>
        (zBoundary q.1.1 β n q.1.2.1 q.1.2.2 q.2).1) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.Polymer.SemiDiscrete.measurable_zBoundary_provider β n
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.Polymer.SemiDiscrete

end
-- FROZEN_ANCHOR_SUFFIX_END
