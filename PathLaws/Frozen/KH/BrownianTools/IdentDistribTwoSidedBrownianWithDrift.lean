-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KH.BrownianTools.IsTwoSidedBrownianWithDrift
public import PathLaws.Brownian.TwoSided
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import PathLaws.Brownian.DriftedLawsAux

@[expose] public section

open MeasureTheory ProbabilityTheory Set
universe u v

namespace PathLaws

theorem identDistrib_two_sided_brownian_with_drift
    {Ω : Type u} {Ω' : Type v} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) (Q : Measure Ω') (B : Ω → C(ℝ, ℝ))
    (B' : Ω' → C(ℝ, ℝ)) (d m : ℝ)
    (hB : is_two_sided_brownian_with_drift B P d m)
    (hB' : is_two_sided_brownian_with_drift B' Q d m) :
    IdentDistrib B B' P Q :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.identDistrib_two_sided_brownian_with_drift_provider P Q B B' d m hB hB'
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws

end
-- FROZEN_ANCHOR_SUFFIX_END
