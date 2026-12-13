-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZInvariance.Setting

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZInvariance

theorem initialProfile_moment {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (S : Setting P)
    (lam p y : ℝ) (hp : 0 < p) :
    Integrable (fun ω => (initialProfile (S.B ω) lam y) ^ p) P ∧
      (∫ ω, (initialProfile (S.B ω) lam y) ^ p ∂P) =
        Real.exp (p * lam * y + p ^ 2 * |y| / 2) ∧
      (∫ ω, (initialProfile (S.B ω) lam y) ^ p ∂P) ≤
        Real.exp ((p * |lam| + p ^ 2 / 2) * |y|) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZInvariance.initialProfile_moment_provider P S lam p y hp
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZInvariance
-- FROZEN_ANCHOR_SUFFIX_END
