-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GreensCDRP.Frozen.Assumptions.ICMTopology
public import Mathlib.Topology.MetricSpace.Polish
import GreensCDRP.Topology.Provider.ICMTopologyPolish

@[expose] public section

namespace GreensCDRP

open MeasureTheory

theorem icm_topology_polish :
    (∀ ψ : {ψ : ℝ → ℝ // Continuous ψ ∧ HasCompactSupport ψ},
      ∀ ζ : ↥(icm ∪ {0}), Integrable ψ.1 ζ.1) ∧
    (∀ ζ : ↥(icm ∪ {0}), ∀ a : ℝ, 0 < a →
      Integrable (fun y : ℝ => Real.exp (-(a * y ^ 2))) ζ.1) ∧
    @PolishSpace ↥(icm ∪ {0}) icmTopology :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact GreensCDRP.Provider.icm_topology_polish
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end GreensCDRP

end
-- FROZEN_ANCHOR_SUFFIX_END
