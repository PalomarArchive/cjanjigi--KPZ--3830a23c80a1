-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZInvariance.Frozen.BI.K1Setting.Setting
public import KPZInvariance.Frozen.BI.K18aFutureIndependence.FutureNoise
public import KPZInvariance.Frozen.BI.K18MainTheorem.TimeTranslateNoiseTest
public import Mathlib.MeasureTheory.Group.Prod
public import KPZInvariance.Provider.MainTheorem.FutureNoiseTimeTranslateLaw

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace KPZInvariance

theorem futureNoise_timeTranslate_law {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (S : Setting P) (t u : ℝ) :
    ∃ e : ↥(GreensCDRP.timeBandL2 (t : EReal) ⊤ (EReal.coe_lt_top t)) ≃
        ↥(GreensCDRP.timeBandL2 ((t + u : ℝ) : EReal) ⊤ (EReal.coe_lt_top (t + u))),
      (∀ h, (e h).1 = timeTranslateNoiseTest u h.1) ∧
      IdentDistrib (fun ω h => futureNoise S.W (t + u) ω (e h))
        (futureNoise S.W t) P P :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZInvariance.futureNoise_timeTranslate_law_provider P S t u
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZInvariance
-- FROZEN_ANCHOR_SUFFIX_END
