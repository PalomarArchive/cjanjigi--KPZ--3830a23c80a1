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
public import PathLaws.Frozen.KH.StationaryOneLevel.ZeroTilt
public import PathLaws.Frozen.KH.StationaryOneLevelLocalization.HalfTilt
public import PathLaws.Frozen.KH.StationaryOneLevelLocalization.SmoothCutoff
public import PathLaws.Frozen.KH.StationaryOneLevelLocalization.SmoothEndpoint
public import PathLaws.Frozen.KH.StationaryOneLevelLocalization.SmoothF
public import PathLaws.Frozen.KH.StationaryOneLevelLocalization.SmoothZ
import PathLaws.Polymer.StationaryOneLevel.LocalizationSmoothAux

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal ContDiff

namespace PathLaws.StationaryOneLevel

theorem smooth_log_endpoint_bounds {β : PositiveReal} {φ : ℝ → ℝ} (hφ : is_mollifier φ)
    (ε : PositiveReal) (A : ℝ≥0) : ∃ C : ℝ, 0 < C ∧ ∀ (M : PolynomialModel β φ)
    (χ : SmoothCutoff M.val ε A) (a : Icc (-(A : ℝ)) A),
      Real.exp (-C * (1 + envelope M)) ≤ smoothZ χ a (zeroTilt β) ∧
      |Real.log (smoothZ χ a (zeroTilt β))| + |Real.log (smoothZ χ a (halfTilt β))| +
        |smoothF χ a| + smoothEndpoint χ a ≤ C * (1 + envelope M ^ 4) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.StationaryOneLevel.smooth_log_endpoint_bounds_provider hφ ε A
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.StationaryOneLevel

end
-- FROZEN_ANCHOR_SUFFIX_END
