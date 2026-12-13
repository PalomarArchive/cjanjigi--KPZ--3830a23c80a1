-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZInvariance.Chaos.GreenIdentificationAux

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology BigOperators

universe u v

namespace KPZInvariance

theorem greenChaosKernel_spec {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (W : GreensCDRP.SpaceTimeNoise Ω)
    (hW : GreensCDRP.IsWhiteNoise P W)
    (I : (n : ℕ) →
      Lp ℝ 2 (volume : Measure (Fin n → ℝ × ℝ)) →L[ℝ] Lp ℝ 2 P)
    (hI : ∀ n, GreensCDRP.IsMultipleWienerIntegral P W n (I n))
    (s : ℝ) (T : {a : ℝ // 0 < a}) (x : ℝ) :
    (∀ (n : ℕ) (y : ℝ),
      (greenChaosKernel n s T x y : (Fin n → ℝ × ℝ) → ℝ) =ᵐ[volume]
        GreensCDRP.rhoK n s y (s + T) x ∧
      ‖I n (greenChaosKernel n s T x y)‖ =
        GreensCDRP.heat T (x - y) * greenChaosNormFactor T n) ∧
    (∀ y : ℝ, (I 0 (greenChaosKernel 0 s T x y) : Ω → ℝ) =ᵐ[P]
      fun _ => GreensCDRP.heat T (x - y)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZInvariance.greenChaosKernel_spec_provider P W hW I hI s T x
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZInvariance

end
-- FROZEN_ANCHOR_SUFFIX_END
