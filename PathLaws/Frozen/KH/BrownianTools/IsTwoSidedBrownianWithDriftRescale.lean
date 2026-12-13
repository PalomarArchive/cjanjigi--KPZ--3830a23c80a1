-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KH.BrownianTools.RescaleBrownianPath
public import PathLaws.Frozen.KH.BrownianTools.IsTwoSidedBrownianWithDrift
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import PathLaws.Brownian.DriftedLawsAux

@[expose] public section

open MeasureTheory Set
universe u v

namespace PathLaws

theorem is_two_sided_brownian_with_drift_rescale
    {Ω : Type u} [MeasurableSpace Ω]
    (P : Measure Ω) (B : Ω → C(ℝ, ℝ)) (d m : ℝ)
    (hB : is_two_sided_brownian_with_drift B P d m)
    (a c : ℝ) (ha : a ≠ 0) (hc : c ≠ 0) :
    is_two_sided_brownian_with_drift
      (fun ω => rescaleBrownianPath a c (B ω)) P
      (c ^ 2 * |a| * d) (c * a * m) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.is_two_sided_brownian_with_drift_rescale_provider P B d m hB a c ha hc
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws

end
-- FROZEN_ANCHOR_SUFFIX_END
