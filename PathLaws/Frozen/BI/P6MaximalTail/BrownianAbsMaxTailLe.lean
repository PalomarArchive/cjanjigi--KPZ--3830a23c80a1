-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Brownian.MaximalTail

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology

namespace PathLaws

theorem brownian_abs_max_tail_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (B : Ω → C(ℝ≥0, ℝ))
    (hB : IsBrownianReal (fun u ω => B ω u) μ)
    (T : ℝ≥0) (hT : 0 < T)
    (a : ℝ) (ha : 0 < a) :
    μ {ω | a ≤ pathAbsMax T (B ω)} ≤
      ENNReal.ofReal
        (4 * Real.exp (-(a ^ 2) / (2 * (T : ℝ)))) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.brownian_abs_max_tail_le_provider μ B hB T hT a ha
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws

end
-- FROZEN_ANCHOR_SUFFIX_END
