-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GreensCDRP.Frozen.Assumptions.ICMDistanceFamily
public import GreensCDRP.Frozen.Assumptions.ICMTopology
public import Mathlib.Topology.MetricSpace.Basic
import GreensCDRP.Topology.Provider.ICMTopologyMetric

@[expose] public section

namespace GreensCDRP

open MeasureTheory

theorem icm_distance_family_metrizes :
    ∀ φ : {φ : ℕ → ℝ → ℝ // IsICMTestFamily φ},
      (∀ ψ : {ψ : ℝ → ℝ // Continuous ψ ∧ HasCompactSupport ψ},
        ∀ ζ : ↥(icm ∪ {0}), Integrable ψ.1 ζ.1) ∧
      (∀ ζ : ↥(icm ∪ {0}), ∀ a : ℝ, 0 < a →
        Integrable (fun y : ℝ => Real.exp (-(a * y ^ 2))) ζ.1) ∧
      ∃ M : MetricSpace ↥(icm ∪ {0}),
        (∀ ζ η : ↥(icm ∪ {0}), @dist _ M.toDist ζ η = icmDistanceFamily φ ζ η) ∧
        M.toUniformSpace.toTopologicalSpace = icmTopology :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact GreensCDRP.Provider.icm_distance_family_metrizes
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end GreensCDRP

end
-- FROZEN_ANCHOR_SUFFIX_END
