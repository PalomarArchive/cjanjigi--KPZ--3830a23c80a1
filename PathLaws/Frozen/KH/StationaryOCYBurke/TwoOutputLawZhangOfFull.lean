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
public import PathLaws.Frozen.KH.BrownianTools.IsTwoSidedBrownianWithDrift
public import PathLaws.Frozen.KH.StationaryOCYBurke.PositiveReal
public import PathLaws.Frozen.KH.StationaryOneLevel.F
public import PathLaws.Frozen.KH.StationaryOneLevel.Model
public import PathLaws.Frozen.KH.StationaryOneLevel.OriginalPath
import PathLaws.KH.Provider.StationaryOCYBurke.TwoOutputLawZhangOfFull

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology ENNReal

namespace PathLaws.StationaryOCY

theorem two_output_law_zhang_of_full {β : PositiveReal} {φ : ℝ → ℝ}
    (P : Measure (StationaryOneLevel.Model β φ)) [IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun M => StationaryOneLevel.originalPath M i) P)
    (hind : IndepFun (fun M => StationaryOneLevel.originalPath M 0)
      (fun M => StationaryOneLevel.originalPath M 1) P) :
    ∃ R D : StationaryOneLevel.Model β φ → C(ℝ, ℝ),
      (∀ᵐ M ∂P, ∀ t : ℝ,
        D M t = StationaryOneLevel.F M 0 (-t) 0 - StationaryOneLevel.F M 0 0 0 + t ∧
        R M t = -StationaryOneLevel.originalPath M 0 (-t) + StationaryOneLevel.originalPath M 1 (-t) -
          StationaryOneLevel.F M 0 (-t) 0 + StationaryOneLevel.F M 0 0 0) ∧
      IsTwoSidedBrownianReal R P ∧ is_two_sided_brownian_with_drift D P 1 1 ∧
      IndepFun R D P :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.StationaryOCY.two_output_law_zhang_of_full_provider P hB hind
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.StationaryOCY

end
-- FROZEN_ANCHOR_SUFFIX_END
