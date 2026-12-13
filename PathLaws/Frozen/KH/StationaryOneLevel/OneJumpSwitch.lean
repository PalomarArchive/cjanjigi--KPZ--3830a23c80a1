-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.WithDensity
public import PathLaws.Frozen.KH.StationaryOneLevel.EntranceProbability
public import PathLaws.Frozen.KH.StationaryOneLevel.Model
public import PathLaws.Frozen.KH.StationaryOneLevel.PositiveReal
public import PathLaws.Frozen.KH.StationaryOneLevel.Q
import PathLaws.Polymer.StationaryOneLevel.Basic

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal

namespace PathLaws.StationaryOneLevel

theorem one_jump_switch {β : PositiveReal} {φ : ℝ → ℝ} (M : Model β φ) (x y : ℝ) (hxy : x < y) :
    (Q M 0 x 0).restrict (Ioi (y - x)) =
      ENNReal.ofReal (entranceProbability M 0 x y 1) •
        (Q M 0 y 0).map (fun η => η + y - x) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.StationaryOneLevel.one_jump_switch_provider M x y hxy
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.StationaryOneLevel

end
-- FROZEN_ANCHOR_SUFFIX_END
