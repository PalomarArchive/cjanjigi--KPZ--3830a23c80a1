-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KH.BrownianTools.IsTwoSidedBrownianWithDrift
public import PathLaws.Brownian.TwoSided
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import PathLaws.Brownian.DriftedLaws

@[expose] public section

open MeasureTheory ProbabilityTheory Set
universe u v

namespace PathLaws

theorem is_two_sided_brownian_with_drift_of_half_add
    {Ω : Type u} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (S V : Ω → C(ℝ, ℝ)) (dS mS dD mD : ℝ)
    (hS : is_two_sided_brownian_with_drift S P dS mS)
    (hV : AEMeasurable V P) (hInd : IndepFun S V P)
    (hD : is_two_sided_brownian_with_drift
      (fun ω => (1 / 2 : ℝ) • (S ω + V ω)) P dD mD)
    (hd : 0 < 4 * dD - dS) :
    is_two_sided_brownian_with_drift V P (4 * dD - dS) (2 * mD - mS) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.is_two_sided_brownian_with_drift_of_half_add_provider P S V dS mS dD mD hS hV hInd hD hd
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws

end
-- FROZEN_ANCHOR_SUFFIX_END
