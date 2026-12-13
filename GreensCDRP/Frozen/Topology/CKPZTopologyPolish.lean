-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GreensCDRP.Frozen.Assumptions.CKPZTopology
public import Mathlib.Topology.MetricSpace.Polish
import GreensCDRP.Topology.Provider.CKPZTopologyPolish

@[expose] public section

namespace GreensCDRP

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

theorem ckpz_topology_polish :
    (∀ f : ↥ckpz, ∀ a : ℝ, 0 < a →
      Integrable (fun x : ℝ => Real.exp (-(a * x ^ 2)) * Real.exp (f.1 x))) ∧
    @PolishSpace ↥ckpz ckpzTopology :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact GreensCDRP.Provider.ckpz_topology_polish
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end GreensCDRP

end
-- FROZEN_ANCHOR_SUFFIX_END
