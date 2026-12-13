-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GreensCDRP.Frozen.Assumptions.CICMDistance
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Topology.ContinuousMap.CompactlySupported

import KPZErgodicity.AppendixD.Provider.CicmMetricAdapter

@[expose] public section

namespace KPZErgodicity.AppendixD

open MeasureTheory TopologicalSpace
open scoped CompactlySupported ENNReal NNReal Topology

/-- `d_CICM`, citing the companion paper's Lemma D.2: its existing CICM carrier and
distance give exactly this appendix's complete separable metric. The Gaussian
integrability clause makes all real integrals in the reused distance explicit. -/
theorem cicm_metric_adapter :
    (∀ f : ↥GreensCDRP.cicm, ∀ a : ℝ, 0 < a →
      Integrable (fun y : ℝ => Real.exp (-(a * y ^ 2)) * f.1 y)) ∧
    ∃ M : MetricSpace ↥GreensCDRP.cicm,
      (∀ f g, @dist _ M.toDist f g = GreensCDRP.cicmDistance f g) ∧
      @CompleteSpace _ M.toUniformSpace ∧
      @SeparableSpace _ M.toUniformSpace.toTopologicalSpace :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZErgodicity.AppendixD.cicm_metric_adapter_provider
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZErgodicity.AppendixD

end
-- FROZEN_ANCHOR_SUFFIX_END
