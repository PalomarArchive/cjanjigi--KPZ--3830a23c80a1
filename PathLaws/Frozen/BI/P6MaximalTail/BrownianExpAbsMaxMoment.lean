-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Brownian.MaximalTail

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology

namespace PathLaws

theorem brownian_exp_abs_max_moment {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (B : Ω → C(ℝ≥0, ℝ))
    (hB : IsBrownianReal (fun u ω => B ω u) μ)
    (T : ℝ≥0) (b : ℝ) :
    Integrable
        (fun ω => Real.exp (b * pathAbsMax T (B ω))) μ ∧
      (∫ ω, Real.exp (b * pathAbsMax T (B ω)) ∂μ) ≤
        4 * Real.exp (b ^ 2 * (T : ℝ) / 2) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.brownian_exp_abs_max_moment_provider μ B hB T b
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws

end
-- FROZEN_ANCHOR_SUFFIX_END
