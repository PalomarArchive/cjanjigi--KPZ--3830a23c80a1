-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZInvariance.Cancellation.FirstMeeting

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology

namespace KPZInvariance

theorem preEntryJ_eq_zero (φ : GaussianAnalysis.RealMollifier)
    (ε : {a : ℝ // 0 < a}) (T : ℝ≥0) (ν : StandardWienerLaw) (x : Fin 2 → ℝ) :
    ∀ᵐ p ∂referencePairLaw ν T x,
      pathFunctionalJ φ ε (pathDifference p.1 p.2) ⟨0, T.2⟩
        ⟨supportEntryStop φ ε p, (supportEntryStop φ ε p).1.2⟩ = 0 :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZInvariance.preEntryJ_eq_zero_provider φ ε T ν x
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZInvariance

end
-- FROZEN_ANCHOR_SUFFIX_END
