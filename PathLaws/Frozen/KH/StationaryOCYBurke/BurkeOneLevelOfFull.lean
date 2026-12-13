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
public import PathLaws.Frozen.KH.StationaryOCYBurke.PositiveReal
public import PathLaws.Frozen.KH.StationaryOneLevel.BottomProcess
public import PathLaws.Frozen.KH.StationaryOneLevel.G
public import PathLaws.Frozen.KH.StationaryOneLevel.Model
public import PathLaws.Frozen.KH.StationaryOneLevel.OriginalPath
public import PathLaws.Frozen.KH.StationaryOneLevel.TopProcess
import PathLaws.KH.Provider.StationaryOCYBurke.BurkeOneLevelOfFull

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology ENNReal

namespace PathLaws.StationaryOCY

theorem burke_one_level_of_full {β : PositiveReal} {φ : ℝ → ℝ}
    (P : Measure (StationaryOneLevel.Model β φ)) [IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun M => StationaryOneLevel.originalPath M i) P)
    (hind : IndepFun (fun M => StationaryOneLevel.originalPath M 0)
      (fun M => StationaryOneLevel.originalPath M 1) P) (c : ℝ) :
    IsBrownianReal (fun s M => StationaryOneLevel.topProcess M c s) P ∧
      IsBrownianReal (fun s M => StationaryOneLevel.bottomProcess M c s) P ∧
      HasLaw (fun M => StationaryOneLevel.G M 0 c) (gammaMeasure β.val⁻¹ (β.val ^ 2)⁻¹) P ∧
      IndepFun (fun M => StationaryOneLevel.topProcess M c) (fun M => StationaryOneLevel.bottomProcess M c) P ∧
      IndepFun (fun M => (StationaryOneLevel.topProcess M c, StationaryOneLevel.bottomProcess M c))
        (fun M => StationaryOneLevel.G M 0 c) P ∧
      (∀ᵐ M ∂P, Continuous (StationaryOneLevel.topProcess M c) ∧
        Continuous (StationaryOneLevel.bottomProcess M c)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.StationaryOCY.burke_one_level_of_full_provider P hB hind c
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.StationaryOCY

end
-- FROZEN_ANCHOR_SUFFIX_END
