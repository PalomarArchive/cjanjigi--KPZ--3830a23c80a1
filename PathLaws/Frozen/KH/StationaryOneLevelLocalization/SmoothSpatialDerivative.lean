-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.Algebra.Group.EvenFunction
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import PathLaws.Frozen.KH.StationaryOneLevel.IsMollifier
public import PathLaws.Frozen.KH.StationaryOneLevel.PolynomialModel
public import PathLaws.Frozen.KH.StationaryOneLevel.PositiveReal
public import PathLaws.Frozen.KH.StationaryOneLevelLocalization.HasSmoothFreeEnergyDerivative
public import PathLaws.Frozen.KH.StationaryOneLevelLocalization.SmoothCutoff
public import PathLaws.Frozen.KH.StationaryOneLevelLocalization.SmoothQ
public import PathLaws.Frozen.KH.StationaryOneLevelLocalization.SmoothRemainder
public import PathLaws.Frozen.KH.StationaryOneLevelLocalization.Velocity
import PathLaws.Polymer.StationaryOneLevel.Localization

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal ContDiff

namespace PathLaws.StationaryOneLevel

theorem smooth_spatial_derivative {β : PositiveReal} {φ : ℝ → ℝ} (hφ : is_mollifier φ)
    (M : PolynomialModel β φ) (ε : PositiveReal) (A : ℝ≥0) (χ : SmoothCutoff M.val ε A)
    (a : Icc (-(A : ℝ)) A) : Integrable (velocity M.val ε a) (smoothQ χ a) ∧
    has_smooth_free_energy_derivative M.val ε χ.val a
      ((∫ t, velocity M.val ε a t ∂smoothQ χ a) + smoothRemainder χ a) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.StationaryOneLevel.smooth_spatial_derivative_provider hφ M ε A χ a
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.StationaryOneLevel

end
-- FROZEN_ANCHOR_SUFFIX_END
