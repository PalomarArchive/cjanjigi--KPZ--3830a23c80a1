-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.Algebra.Group.EvenFunction
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import PathLaws.Frozen.KH.StationaryOneLevel.IsMollifier
public import PathLaws.Frozen.KH.StationaryOneLevel.PolynomialModel
public import PathLaws.Frozen.KH.StationaryOneLevel.PositiveReal
public import PathLaws.Frozen.KH.StationaryOneLevelLocalization.IsTerminalCutoff
public import PathLaws.Frozen.KH.StationaryOneLevelLocalization.SmoothCutoffDomain
import PathLaws.Polymer.StationaryOneLevel.Localization

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal ContDiff

namespace PathLaws.StationaryOneLevel

theorem smooth_cutoff_domain_of_polynomial {β : PositiveReal} {φ : ℝ → ℝ}
    (hφ : is_mollifier φ) (M : PolynomialModel β φ) (ε : PositiveReal)
    (A : ℝ≥0) (χ : ℝ → ℝ) (hχ : is_terminal_cutoff A χ) :
    smooth_cutoff_domain M.val ε A χ :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.StationaryOneLevel.smooth_cutoff_domain_of_polynomial_provider hφ M ε A χ hχ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.StationaryOneLevel

end
-- FROZEN_ANCHOR_SUFFIX_END
