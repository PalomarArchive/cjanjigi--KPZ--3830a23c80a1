-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KH.BrownianTools.IsTwoSidedBrownianWithDrift
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import PathLaws.Brownian.DriftedLawsExistence

@[expose] public section

open MeasureTheory Set
universe u v

namespace PathLaws

theorem existsUnique_two_sided_brownian_with_drift_law
    (d m : ℝ) (hd : 0 < d) :
    ∃! P : Measure C(ℝ, ℝ),
      IsProbabilityMeasure P ∧ is_two_sided_brownian_with_drift id P d m :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.existsUnique_two_sided_brownian_with_drift_law_provider d m hd
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws

end
-- FROZEN_ANCHOR_SUFFIX_END
