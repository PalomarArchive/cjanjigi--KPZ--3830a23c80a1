-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZInvariance.Mollified.PathKernels

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology

namespace KPZInvariance

theorem mollifiedHeight_exponential_moment {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (S : Setting P)
    (φ : GaussianAnalysis.RealMollifier) (ε : {a : ℝ // 0 < a}) (p y : ℝ) :
    Integrable (fun ω => Real.exp (p * mollifiedHeight φ ε (S.B ω) y)) P ∧
    (∫ ω, Real.exp (p * mollifiedHeight φ ε (S.B ω) y) ∂P) =
      Real.exp (p ^ 2 * ‖φ.intervalTest ε y‖ ^ 2 / 2) ∧
    (∫ ω, Real.exp (p * mollifiedHeight φ ε (S.B ω) y) ∂P) ≤
      Real.exp (p ^ 2 * |y| / 2) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZInvariance.mollifiedHeight_exponential_moment_provider P S φ ε p y
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZInvariance
-- FROZEN_ANCHOR_SUFFIX_END
