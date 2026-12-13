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

theorem identDistrib_of_brownian_add
    {Ω : Type u} {Ω' : Type v} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) (Q : Measure Ω')
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (S V : Ω → C(ℝ, ℝ)) (S' V' : Ω' → C(ℝ, ℝ)) (d m : ℝ)
    (hS : is_two_sided_brownian_with_drift S P d m)
    (hS' : is_two_sided_brownian_with_drift S' Q d m)
    (hV : AEMeasurable V P) (hV' : AEMeasurable V' Q)
    (hInd : IndepFun S V P) (hInd' : IndepFun S' V' Q)
    (hSum : IdentDistrib (fun ω => S ω + V ω) (fun ω => S' ω + V' ω) P Q) :
    IdentDistrib V V' P Q :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.identDistrib_of_brownian_add_provider P Q S V S' V' d m hS hS' hV hV' hInd hInd' hSum
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws

end
-- FROZEN_ANCHOR_SUFFIX_END
