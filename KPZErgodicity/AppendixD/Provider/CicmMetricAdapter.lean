module

public import GreensCDRP.Topology.Provider.CICMMetric

@[expose] public section

namespace KPZErgodicity.AppendixD

open MeasureTheory TopologicalSpace

/-- For `d_CICM`, the companion paper's Lemma D.2 supplies the complete separable
metric on the same continuous positive density carrier, with Gaussian integrability. -/
theorem cicm_metric_adapter_provider :
    (∀ f : ↥GreensCDRP.cicm, ∀ a : ℝ, 0 < a →
      Integrable (fun y : ℝ => Real.exp (-(a * y ^ 2)) * f.1 y)) ∧
    ∃ M : MetricSpace ↥GreensCDRP.cicm,
      (∀ f g, @dist _ M.toDist f g = GreensCDRP.cicmDistance f g) ∧
      @CompleteSpace _ M.toUniformSpace ∧
      @SeparableSpace _ M.toUniformSpace.toTopologicalSpace := by
  -- Apply the cited metric result with its identical carrier and distance.
  exact GreensCDRP.Provider.cicm_complete_separable_metric

end KPZErgodicity.AppendixD

end
