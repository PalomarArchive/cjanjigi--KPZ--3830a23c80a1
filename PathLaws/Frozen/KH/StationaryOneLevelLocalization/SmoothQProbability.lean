-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.Algebra.Group.EvenFunction
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import PathLaws.Frozen.KH.StationaryOneLevel.Model
public import PathLaws.Frozen.KH.StationaryOneLevel.PositiveReal
public import PathLaws.Frozen.KH.StationaryOneLevel.Reference
public import PathLaws.Frozen.KH.StationaryOneLevelLocalization.SmoothCutoff
public import PathLaws.Frozen.KH.StationaryOneLevelLocalization.SmoothDensity
public import PathLaws.Frozen.KH.StationaryOneLevelLocalization.SmoothQ
public import PathLaws.Frozen.KH.StationaryOneLevelLocalization.Velocity
import PathLaws.Polymer.StationaryOneLevel.LocalizationAux

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal ContDiff

namespace PathLaws.StationaryOneLevel

theorem smoothQ_probability {β : PositiveReal} {φ : ℝ → ℝ} {M : Model β φ}
    {ε : PositiveReal} {A : ℝ≥0} (χ : SmoothCutoff M ε A) (a : Icc (-(A : ℝ)) A) :
    (∀ t, 0 ≤ smoothDensity χ a t) ∧ Integrable (smoothDensity χ a) (reference β 0) ∧
    (∫ t, smoothDensity χ a t ∂reference β 0) = 1 ∧ IsProbabilityMeasure (smoothQ χ a) ∧
    Integrable (fun t : ℝ => t) (smoothQ χ a) ∧ Integrable (velocity M ε a) (smoothQ χ a) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.StationaryOneLevel.smoothQ_probability_provider χ a
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.StationaryOneLevel

end
-- FROZEN_ANCHOR_SUFFIX_END
