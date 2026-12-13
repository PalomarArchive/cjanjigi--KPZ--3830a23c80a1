-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.Algebra.Group.EvenFunction
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import PathLaws.Frozen.KH.StationaryOneLevel.Envelope
public import PathLaws.Frozen.KH.StationaryOneLevel.IsMollifier
public import PathLaws.Frozen.KH.StationaryOneLevel.PolynomialModel
public import PathLaws.Frozen.KH.StationaryOneLevel.PositiveReal
public import PathLaws.Frozen.KH.StationaryOneLevelLocalization.SmoothCutoff
public import PathLaws.Frozen.KH.StationaryOneLevelLocalization.SmoothG
public import PathLaws.Frozen.KH.StationaryOneLevelLocalization.SmoothRemainder
import PathLaws.Polymer.StationaryOneLevel.LocalizationSmoothAux

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal ContDiff

namespace PathLaws.StationaryOneLevel

theorem smooth_remainder_bound {β : PositiveReal} {φ : ℝ → ℝ} (hφ : is_mollifier φ)
    (ε : PositiveReal) (A : ℝ≥0) : ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ (M : PolynomialModel β φ) (χ : SmoothCutoff M.val ε A) (a : Icc (-(A : ℝ)) A),
      smoothG χ a ≤ Real.exp (C * (1 + envelope M)) ∧
      |smoothRemainder χ a| ≤ C * (1 + envelope M ^ 5 + Real.exp (c * envelope M)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.StationaryOneLevel.smooth_remainder_bound_provider hφ ε A
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.StationaryOneLevel

end
-- FROZEN_ANCHOR_SUFFIX_END
