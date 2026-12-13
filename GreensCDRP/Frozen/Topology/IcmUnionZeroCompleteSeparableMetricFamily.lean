-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GreensCDRP.Frozen.Assumptions.ICMDistanceFamily
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.UniformSpace.Cauchy
public import Mathlib.Topology.Bases
import GreensCDRP.Topology.Provider.ICMMetricFamily

@[expose] public section

namespace GreensCDRP

open MeasureTheory

theorem icm_union_zero_complete_separable_metric_family :
    ∀ φ : {φ : ℕ → ℝ → ℝ // IsICMTestFamily φ},
      (∀ ζ : ↥(icm ∪ {0}), ∀ j : ℕ, Integrable (φ.1 j) ζ.1) ∧
      (∀ ζ : ↥(icm ∪ {0}), ∀ a : ℝ, 0 < a →
        Integrable (fun y : ℝ => Real.exp (-(a * y ^ 2))) ζ.1) ∧
      ∃ M : MetricSpace ↥(icm ∪ {0}),
        (∀ ζ η : ↥(icm ∪ {0}), @dist _ M.toDist ζ η = icmDistanceFamily φ ζ η) ∧
        @CompleteSpace _ M.toUniformSpace ∧
        @TopologicalSpace.SeparableSpace _ M.toUniformSpace.toTopologicalSpace :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact GreensCDRP.Provider.icm_union_zero_complete_separable_metric_family
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end GreensCDRP

end
-- FROZEN_ANCHOR_SUFFIX_END

