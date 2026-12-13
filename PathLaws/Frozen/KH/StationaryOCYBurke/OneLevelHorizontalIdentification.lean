-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import PathLaws.Frozen.KH.StationaryOCYBurke.Horizontal
public import PathLaws.Frozen.KH.StationaryOCYBurke.HorizontalInterval
public import PathLaws.Frozen.KH.StationaryOCYBurke.IntegralDomain
public import PathLaws.Frozen.KH.StationaryOCYBurke.OneLevelPath
public import PathLaws.Frozen.KH.StationaryOCYBurke.PositiveReal
public import PathLaws.Frozen.KH.StationaryOneLevel.BottomProcess
public import PathLaws.Frozen.KH.StationaryOneLevel.Model
public import PathLaws.Frozen.KH.StationaryOneLevel.OriginalPath
public import PathLaws.Frozen.KH.StationaryOneLevel.TopProcess
import PathLaws.Polymer.StationaryOCY.Moments

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology ENNReal

namespace PathLaws.StationaryOCY

theorem one_level_horizontal_identification {β : PositiveReal} {φ : ℝ → ℝ}
    (M : StationaryOneLevel.Model β φ) (c : ℝ) :
    ∃ h : integral_domain β (fun i => StationaryOneLevel.originalPath M i),
      (fun s : ℝ≥0 => horizontal (n := 1) ⟨(fun i => StationaryOneLevel.originalPath M i), h⟩
        (oneLevelPath c) 0 ⟨s, by simp [horizontalInterval]⟩) = StationaryOneLevel.bottomProcess M c ∧
      (fun s : ℝ≥0 => horizontal (n := 1) ⟨(fun i => StationaryOneLevel.originalPath M i), h⟩
        (oneLevelPath c) 1 ⟨s, by simp [horizontalInterval]⟩) = StationaryOneLevel.topProcess M c :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.StationaryOCY.one_level_horizontal_identification_provider M c
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.StationaryOCY

end
-- FROZEN_ANCHOR_SUFFIX_END
