-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import PathLaws.Frozen.BI.P2TwoSided.IsTwoSidedBrownianReal
public import PathLaws.Frozen.KH.StationaryOCYBurke.Environment
public import PathLaws.Frozen.KH.StationaryOCYBurke.LastPassageModel
import PathLaws.Polymer.StationaryOCY.Burke

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology ENNReal

namespace PathLaws.StationaryOCY

theorem last_passage_model_law (n : ℕ)
    (P : Measure (Environment n)) [IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun B => B i) P) :
    ∃! ν : Measure (LastPassageModel n), IsProbabilityMeasure ν ∧ ν.map Subtype.val = P :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.StationaryOCY.last_passage_model_law_provider n P hB
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.StationaryOCY

end
-- FROZEN_ANCHOR_SUFFIX_END
