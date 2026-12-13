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

theorem brownian_half_sub_half_add_independent
    {Ω : Type u} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (S V : Ω → C(ℝ, ℝ)) (d s v : ℝ)
    (hS : is_two_sided_brownian_with_drift S P d s)
    (hV : is_two_sided_brownian_with_drift V P d v)
    (hInd : IndepFun S V P) :
    is_two_sided_brownian_with_drift
        (fun ω => (1 / 2 : ℝ) • (S ω - V ω)) P (d / 2) ((s - v) / 2) ∧
      is_two_sided_brownian_with_drift
        (fun ω => (1 / 2 : ℝ) • (S ω + V ω)) P (d / 2) ((s + v) / 2) ∧
      IndepFun (fun ω => (1 / 2 : ℝ) • (S ω - V ω))
        (fun ω => (1 / 2 : ℝ) • (S ω + V ω)) P :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.brownian_half_sub_half_add_independent_provider P S V d s v hS hV hInd
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws

end
-- FROZEN_ANCHOR_SUFFIX_END
