-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GreensCDRP.Frozen.Assumptions.CICMDistance
public import GreensCDRP.Frozen.Assumptions.CICMTopology
public import Mathlib.Topology.MetricSpace.Basic
import GreensCDRP.Topology.Provider.CICMTopologyMetric

@[expose] public section

namespace GreensCDRP

open MeasureTheory

theorem cicm_distance_metrizes :
    (∀ f : ↥cicm, ∀ a : ℝ, 0 < a →
      Integrable (fun y : ℝ => Real.exp (-(a * y ^ 2)) * f.1 y)) ∧
    ∃ M : MetricSpace ↥cicm,
      (∀ f g : ↥cicm, @dist _ M.toDist f g = cicmDistance f g) ∧
      M.toUniformSpace.toTopologicalSpace = cicmTopology :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact GreensCDRP.Provider.cicm_distance_metrizes
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end GreensCDRP

end
-- FROZEN_ANCHOR_SUFFIX_END
