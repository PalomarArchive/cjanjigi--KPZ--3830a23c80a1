-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZInvariance.FourPath.SecondMoment

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology

namespace KPZInvariance

theorem fourPath_gaussian_average {Ω ι : Type*} [MeasurableSpace Ω] [Encodable ι]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete] (S : Setting P)
    (b : HilbertBasis ι ℝ (Lp ℝ 2 (volume : Measure (ℝ × ℝ))))
    (φ : GaussianAnalysis.RealMollifier) (ε : {a : ℝ // 0 < a}) (hε : ε.1 ≤ 1)
    (s : ℝ) (T : ℝ≥0) (hT : 0 < T)
    (X : Fin 4 → C(Icc (0 : ℝ) (T : ℝ), ℝ)) :
    Integrable (fun ω => ∏ i : Fin 4, pathWeight S b φ ε s T (X i) ω) P ∧
    (∫ ω, ∏ i : Fin 4, pathWeight S b φ ε s T (X i) ω ∂P) =
      fourPathAveragedWeight φ ε X :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZInvariance.fourPath_gaussian_average_provider P S b φ ε hε s T hT X
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZInvariance

end
-- FROZEN_ANCHOR_SUFFIX_END
