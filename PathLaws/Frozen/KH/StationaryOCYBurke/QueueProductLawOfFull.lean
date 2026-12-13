-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import PathLaws.Frozen.KH.BrownianTools.IsTwoSidedBrownianWithDrift
public import PathLaws.Frozen.KH.Queues.IsD
public import PathLaws.Frozen.KH.Queues.IsR
public import PathLaws.Frozen.KH.Queues.PinnedPath
public import PathLaws.Frozen.KH.Queues.PinnedPathCoeFun
public import PathLaws.Frozen.KH.Queues.PositiveTemperature
import PathLaws.KH.Provider.StationaryOCYBurke.QueueProductLawOfFull

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology ENNReal

namespace PathLaws.StationaryOCY

theorem queue_product_law_of_full {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (β : Queues.PositiveTemperature) (a b : ℝ) (hab : a < b)
    (B Y : Ω → Queues.PinnedPath)
    (hB : is_two_sided_brownian_with_drift (fun ω => (B ω).val) P 1 a)
    (hY : is_two_sided_brownian_with_drift (fun ω => (Y ω).val) P 1 b)
    (hind : IndepFun B Y P) :
    ∃ R D : Ω → Queues.PinnedPath,
      (∀ᵐ ω ∂P, Queues.is_r β (B ω) (Y ω) (R ω) ∧ Queues.is_d β (B ω) (Y ω) (D ω)) ∧
      IdentDistrib (fun ω => (R ω, D ω)) (fun ω => (B ω, Y ω)) P P :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.StationaryOCY.queue_product_law_of_full_provider P β a b hab B Y hB hY hind
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.StationaryOCY

end
-- FROZEN_ANCHOR_SUFFIX_END
