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

theorem brownian_sum_sub_independent
    {Ω : Type u} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (B Y : Ω → C(ℝ, ℝ)) (d b y : ℝ)
    (hB : is_two_sided_brownian_with_drift B P d b)
    (hY : is_two_sided_brownian_with_drift Y P d y)
    (hInd : IndepFun B Y P) :
    is_two_sided_brownian_with_drift (fun ω => B ω + Y ω) P (2 * d) (b + y) ∧
      is_two_sided_brownian_with_drift (fun ω => Y ω - B ω) P (2 * d) (y - b) ∧
      IndepFun (fun ω => B ω + Y ω) (fun ω => Y ω - B ω) P :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.brownian_sum_sub_independent_provider P B Y d b y hB hY hInd
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws

end
-- FROZEN_ANCHOR_SUFFIX_END
