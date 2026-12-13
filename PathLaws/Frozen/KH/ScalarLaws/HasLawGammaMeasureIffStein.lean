-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KH.ScalarLaws.SatisfiesGammaSteinIdentity
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.HasLaw
import PathLaws.Probability.ScalarLaws

@[expose] public section

open MeasureTheory ProbabilityTheory Set

namespace PathLaws

theorem hasLaw_gammaMeasure_iff_stein
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (G : Ω → ℝ) (hG : AEMeasurable G P) (hpos : ∀ᵐ ω ∂P, 0 < G ω)
    (a r : ℝ) (ha : 0 < a) (hr : 0 < r) :
    HasLaw G (gammaMeasure a r) P ↔
      satisfies_gamma_stein_identity (P.map G) a r :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.hasLaw_gammaMeasure_iff_stein_provider P G hG hpos a r ha hr
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws

end
-- FROZEN_ANCHOR_SUFFIX_END
