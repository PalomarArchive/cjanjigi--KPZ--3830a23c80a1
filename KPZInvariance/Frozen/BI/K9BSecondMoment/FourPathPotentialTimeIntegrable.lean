-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZInvariance.FourPath.SecondMoment

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology

namespace KPZInvariance

theorem fourPathPotential_time_integrable (φ : GaussianAnalysis.RealMollifier)
    (ε : {a : ℝ // 0 < a}) {T : ℝ≥0}
    (X : Fin 4 → C(Icc (0 : ℝ) (T : ℝ), ℝ)) :
    Integrable (fun v : Iic T => fourPathPotential φ ε (fourPathPosition X v))
      (PathLaws.occupationTimeMeasure T) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZInvariance.fourPathPotential_time_integrable_provider φ ε X
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZInvariance

end
-- FROZEN_ANCHOR_SUFFIX_END
