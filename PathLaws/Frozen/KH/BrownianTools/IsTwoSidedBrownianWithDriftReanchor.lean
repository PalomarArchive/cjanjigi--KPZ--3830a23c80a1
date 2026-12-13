-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KH.BrownianTools.IsTwoSidedBrownianWithDrift
public import PathLaws.Brownian.TwoSided
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import PathLaws.Brownian.DriftedLawsAux

@[expose] public section

open MeasureTheory Set
universe u v

namespace PathLaws

theorem is_two_sided_brownian_with_drift_reanchor
    {Ω : Type u} [MeasurableSpace Ω]
    (P : Measure Ω) (B : Ω → C(ℝ, ℝ)) (d m : ℝ)
    (hB : is_two_sided_brownian_with_drift B P d m) (a : ℝ) :
    is_two_sided_brownian_with_drift
      (fun ω => reanchorPath a (B ω)) P d m :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.is_two_sided_brownian_with_drift_reanchor_provider P B d m hB a
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws

end
-- FROZEN_ANCHOR_SUFFIX_END
