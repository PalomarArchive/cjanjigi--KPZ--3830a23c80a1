-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZInvariance.IBP.ForcingAux

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace KPZInvariance

theorem forcing_self_contraction (φ : GaussianAnalysis.RealMollifier)
    (ε : {a : ℝ // 0 < a}) (s : ℝ) (T : ℝ≥0)
    (X : C(Icc (0 : ℝ) (T : ℝ), ℝ)) :
    deriv (φ.covariance ε) 0 = 0 ∧
    polymerShiftCoefficient φ ε s T
      (polymerInsertionDirection φ ε s T .forcing X) X = 0 :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZInvariance.forcing_self_contraction_provider φ ε s T X
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZInvariance

end
-- FROZEN_ANCHOR_SUFFIX_END
