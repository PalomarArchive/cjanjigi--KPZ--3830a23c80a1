-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Brownian.MaximalTail

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology

namespace PathLaws

theorem brownian_exp_l1_max_moment {Ω : Type*} [MeasurableSpace Ω]
    {ι : Type*} [Fintype ι]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (B : ι → Ω → C(ℝ≥0, ℝ))
    (hB : ∀ i, IsBrownianReal (fun u ω => B i ω u) μ)
    (T : ℝ≥0) (b : ℝ) (x : ι → ℝ) :
    Integrable
        (fun ω =>
          Real.exp (b * pathL1Max T x (fun i => B i ω))) μ ∧
      (∫ ω,
        Real.exp (b * pathL1Max T x (fun i => B i ω)) ∂μ) ≤
        4 *
          Real.exp
            (((Fintype.card ι : ℝ) * b) ^ 2 *
              (T : ℝ) / 2) *
          Real.exp (|b| * ∑ i, |x i|) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.brownian_exp_l1_max_moment_provider μ B hB T b x
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws

end
-- FROZEN_ANCHOR_SUFFIX_END
