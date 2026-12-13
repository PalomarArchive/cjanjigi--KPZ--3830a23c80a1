-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GreensCDRP.Frozen.Assumptions.CICMTopology
public import Mathlib.Topology.MetricSpace.Polish
import GreensCDRP.Topology.Provider.CICMTopologyPolish

@[expose] public section

namespace GreensCDRP

open MeasureTheory

theorem cicm_topology_polish :
    (∀ f : ↥cicm, ∀ a : ℝ, 0 < a →
      Integrable (fun y : ℝ => Real.exp (-(a * y ^ 2)) * f.1 y)) ∧
    @PolishSpace ↥cicm cicmTopology :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact GreensCDRP.Provider.cicm_topology_polish
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end GreensCDRP

end
-- FROZEN_ANCHOR_SUFFIX_END
