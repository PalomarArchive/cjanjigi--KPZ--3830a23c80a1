-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZInvariance.Mollified.PathKernels

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology
open scoped ContDiff

namespace KPZInvariance

theorem mollifiedHeight_smooth (φ : GaussianAnalysis.RealMollifier)
    (ε : {a : ℝ // 0 < a}) (B : C(ℝ, ℝ)) :
    (∀ y : ℝ, Integrable (fun v => φ.rescale ε v * (B (y - v) - B (-v)))) ∧
    ContDiff ℝ ∞ (mollifiedHeight φ ε B) ∧
    mollifiedHeight φ ε B 0 = 0 ∧
    ∀ y, HasDerivAt (mollifiedHeight φ ε B) (mollifiedSlope φ ε B y) y :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZInvariance.mollifiedHeight_smooth_provider φ ε B
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZInvariance
-- FROZEN_ANCHOR_SUFFIX_END
