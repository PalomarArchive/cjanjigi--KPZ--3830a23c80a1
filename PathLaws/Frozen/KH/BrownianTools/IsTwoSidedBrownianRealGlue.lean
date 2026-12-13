-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KH.BrownianTools.GlueBrownianHalves
public import PathLaws.Brownian.TwoSided
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import PathLaws.Brownian.DriftedLawsAux

@[expose] public section

open MeasureTheory ProbabilityTheory Set NNReal
universe u v

namespace PathLaws

theorem isTwoSidedBrownianReal_glue
    {Ω : Type u} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (B N : Ω → C(ℝ≥0, ℝ))
    (hB : IsBrownianReal (fun t ω => B ω t) P)
    (hN : IsBrownianReal (fun t ω => N ω t) P)
    (hInd : IndepFun B N P) :
    IsTwoSidedBrownianReal (fun ω => glueBrownianHalves (B ω) (N ω)) P :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.isTwoSidedBrownianReal_glue_provider P B N hB hN hInd
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws

end
-- FROZEN_ANCHOR_SUFFIX_END
