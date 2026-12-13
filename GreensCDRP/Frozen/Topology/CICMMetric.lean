-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GreensCDRP.Frozen.Assumptions.CICMDistance
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.UniformSpace.Cauchy
public import Mathlib.Topology.Bases
import GreensCDRP.Topology.Provider.CICMMetric

@[expose] public section

namespace GreensCDRP

open MeasureTheory

theorem cicm_complete_separable_metric :
    (∀ f : ↥cicm, ∀ a : ℝ, 0 < a →
        Integrable (fun y : ℝ => Real.exp (-(a * y ^ 2)) * f.1 y)) ∧
      ∃ M : MetricSpace ↥cicm,
        (∀ f g : ↥cicm, @dist _ M.toDist f g = cicmDistance f g) ∧
        @CompleteSpace _ M.toUniformSpace ∧
        @TopologicalSpace.SeparableSpace _ M.toUniformSpace.toTopologicalSpace :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact GreensCDRP.Provider.cicm_complete_separable_metric
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end GreensCDRP

end
-- FROZEN_ANCHOR_SUFFIX_END

