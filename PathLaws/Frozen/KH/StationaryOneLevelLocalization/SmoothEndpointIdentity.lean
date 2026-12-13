-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.Algebra.Group.EvenFunction
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import PathLaws.Frozen.KH.StationaryOneLevel.IsMollifier
public import PathLaws.Frozen.KH.StationaryOneLevel.Noise
public import PathLaws.Frozen.KH.StationaryOneLevel.PolynomialModel
public import PathLaws.Frozen.KH.StationaryOneLevel.PositiveReal
public import PathLaws.Frozen.KH.StationaryOneLevelLocalization.SmoothCutoff
public import PathLaws.Frozen.KH.StationaryOneLevelLocalization.SmoothG
public import PathLaws.Frozen.KH.StationaryOneLevelLocalization.SmoothQ
public import PathLaws.Frozen.KH.StationaryOneLevelLocalization.SmoothRemainder
import PathLaws.Polymer.StationaryOneLevel.LocalizationAux

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal ContDiff

namespace PathLaws.StationaryOneLevel

theorem smooth_endpoint_identity {β : PositiveReal} {φ : ℝ → ℝ} (hφ : is_mollifier φ)
    (M : PolynomialModel β φ) (ε : PositiveReal) (A : ℝ≥0) (χ : SmoothCutoff M.val ε A)
    (a : Icc (-(A : ℝ)) A) :
    Integrable (fun t => noise M.val ε 0 (a + t) + noise M.val ε 1 (a + t)) (smoothQ χ a) ∧
    smoothRemainder χ a = 1 - smoothG χ a / β.val -
      ∫ t, noise M.val ε 0 (a + t) + noise M.val ε 1 (a + t) ∂smoothQ χ a :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.StationaryOneLevel.smooth_endpoint_identity_provider hφ M ε A χ a
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.StationaryOneLevel

end
-- FROZEN_ANCHOR_SUFFIX_END
