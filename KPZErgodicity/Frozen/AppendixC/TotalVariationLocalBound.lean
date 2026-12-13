-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZErgodicity.Frozen.AppendixC.VariationNorm
public import KPZErgodicity.Frozen.AppendixC.EventDifferenceSup
public import KPZErgodicity.Frozen.AppendixC.DensityDeficit

import KPZErgodicity.AppendixC.Provider.TotalVariationLocalBound

@[expose] public section

namespace KPZErgodicity.AppendixC

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

/-- `lm:var-dist`: a localized density deficit bounds the signed event supremum,
which bounds half the unhalved variation norm. The `withDensity` identity says
that `f` is the chosen nonnegative measurable version of `dQ/dP`. -/
theorem total_variation_local_bound {Ω : Type*} [MeasurableSpace Ω]
    (P Q : ProbabilityMeasure Ω) (hQP : (Q : Measure Ω) ≪ (P : Measure Ω))
    (f : Ω → ℝ≥0) (hf : Measurable f)
    (h_density : (P : Measure Ω).withDensity (fun ω => (f ω : ℝ≥0∞)) = (Q : Measure Ω))
    (B : Set Ω) (hB : MeasurableSet B) :
    Integrable (fun ω => (f ω : ℝ)) (P : Measure Ω) ∧
    IntegrableOn (densityDeficit f) B (P : Measure Ω) ∧
    (1 / 2 : ℝ) * variationNorm P Q ≤ eventDifferenceSup P Q ∧
    eventDifferenceSup P Q ≤
      (∫ ω in B, densityDeficit f ω ∂(P : Measure Ω)) + (P : Measure Ω).real Bᶜ :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZErgodicity.AppendixC.total_variation_local_bound_provider P Q hQP f hf h_density B hB
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZErgodicity.AppendixC

end
-- FROZEN_ANCHOR_SUFFIX_END
