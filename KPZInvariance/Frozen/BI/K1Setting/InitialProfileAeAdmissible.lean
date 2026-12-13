-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZInvariance.Setting

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZInvariance

theorem initialProfile_ae_admissible {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (S : Setting P) (lam : ℝ) :
    ∀ᵐ ω ∂P,
      initialProfile (S.B ω) lam 0 = 1 ∧
      (∀ y : ℝ, 0 < initialProfile (S.B ω) lam y) ∧
      (initialProfile (S.B ω) lam : ℝ → ℝ) ∈ GreensCDRP.cicm ∧
      GreensCDRP.initialDensityMeasure (initialProfile (S.B ω) lam) ∈ GreensCDRP.icm ∧
      IsLocallyFiniteMeasure
        (GreensCDRP.initialDensityMeasure (initialProfile (S.B ω) lam)) ∧
      ∀ a : ℝ, 0 < a →
        Integrable (fun y => Real.exp (-(a * y ^ 2)) * initialProfile (S.B ω) lam y)
          (volume : Measure ℝ) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZInvariance.initialProfile_ae_admissible_provider P S lam
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZInvariance
-- FROZEN_ANCHOR_SUFFIX_END
