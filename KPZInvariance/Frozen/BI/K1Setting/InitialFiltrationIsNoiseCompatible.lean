-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZInvariance.Setting

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZInvariance

theorem initialFiltration_isNoiseCompatible {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete]
    (S : Setting P) (lam s : ℝ) :
    Measurable (fun ω => initialProfile (S.B ω) lam) ∧
      Measurable[initialFiltration P S.W (fun ω => initialProfile (S.B ω) lam) s s le_rfl]
        (fun ω => initialProfile (S.B ω) lam) ∧
      GreensCDRP.IsNoiseCompatible P S.W s
        (initialFiltration P S.W (fun ω => initialProfile (S.B ω) lam) s) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZInvariance.initialFiltration_isNoiseCompatible_provider P S lam s
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZInvariance
-- FROZEN_ANCHOR_SUFFIX_END
