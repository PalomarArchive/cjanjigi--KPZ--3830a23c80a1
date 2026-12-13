-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Brownian.TwoSided
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import PathLaws.Brownian.DriftedLaws

@[expose] public section

open MeasureTheory ProbabilityTheory Set
universe u v

namespace PathLaws

theorem identDistrib_of_gaussian_add
    {Ω : Type u} {Ω' : Type v} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) (Q : Measure Ω')
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {ι : Type*} [Fintype ι]
    (S V : Ω → (ι → ℝ)) (S' V' : Ω' → (ι → ℝ))
    (hS : HasGaussianLaw S P) (hSS' : IdentDistrib S S' P Q)
    (hV : AEMeasurable V P) (hV' : AEMeasurable V' Q)
    (hInd : IndepFun S V P) (hInd' : IndepFun S' V' Q)
    (hSum : IdentDistrib (fun ω => S ω + V ω) (fun ω => S' ω + V' ω) P Q) :
    IdentDistrib V V' P Q :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.identDistrib_of_gaussian_add_provider P Q S V S' V' hS hSS' hV hV' hInd hInd' hSum
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws

end
-- FROZEN_ANCHOR_SUFFIX_END
