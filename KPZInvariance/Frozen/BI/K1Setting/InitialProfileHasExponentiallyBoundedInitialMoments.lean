-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZInvariance.Setting

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZInvariance

theorem initialProfile_hasExponentiallyBoundedInitialMoments
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (S : Setting P) (lam : ℝ) :
    GreensCDRP.HasExponentiallyBoundedInitialMoments P
      (fun ω => initialProfile (S.B ω) lam) ∧
      ∀ p : ℝ, 0 < p →
        0 < 1 + p * |lam| + p ^ 2 / 2 ∧
        (∀ y : ℝ, Integrable (fun ω => (initialProfile (S.B ω) lam y) ^ p) P) ∧
        (⨆ y : ℝ, ENNReal.ofReal
          (Real.exp (-((1 + p * |lam| + p ^ 2 / 2) * |y|))) *
            ∫⁻ ω, ‖initialProfile (S.B ω) lam y‖ₑ ^ p ∂P) ≤ 1 :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZInvariance.initialProfile_hasExponentiallyBoundedInitialMoments_provider P S lam
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZInvariance
-- FROZEN_ANCHOR_SUFFIX_END
