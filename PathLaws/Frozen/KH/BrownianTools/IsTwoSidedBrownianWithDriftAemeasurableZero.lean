-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KH.BrownianTools.IsTwoSidedBrownianWithDrift
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import PathLaws.Brownian.DriftedLawsAux

@[expose] public section

open MeasureTheory Set
universe u v

namespace PathLaws

theorem is_two_sided_brownian_with_drift_aemeasurable_zero
    {Ω : Type u} [MeasurableSpace Ω]
    (P : Measure Ω) (B : Ω → C(ℝ, ℝ)) (d m : ℝ)
    (hB : is_two_sided_brownian_with_drift B P d m) :
    AEMeasurable B P ∧ ∀ᵐ ω ∂P, B ω 0 = 0 :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.is_two_sided_brownian_with_drift_aemeasurable_zero_provider P B d m hB
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws

end
-- FROZEN_ANCHOR_SUFFIX_END
