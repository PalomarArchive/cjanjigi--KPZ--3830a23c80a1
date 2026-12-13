-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.Algebra.Group.EvenFunction
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import PathLaws.Frozen.KH.StationaryOneLevel.CompactMaximum
public import PathLaws.Frozen.KH.StationaryOneLevel.IsMollifier
public import PathLaws.Frozen.KH.StationaryOneLevel.PolynomialModel
public import PathLaws.Frozen.KH.StationaryOneLevel.PositiveReal
public import PathLaws.Frozen.KH.StationaryOneLevel.ZeroTilt
public import PathLaws.Frozen.KH.StationaryOneLevelLocalization.SmoothCutoff
public import PathLaws.Frozen.KH.StationaryOneLevelLocalization.SmoothDensity
public import PathLaws.Frozen.KH.StationaryOneLevelLocalization.SmoothF
public import PathLaws.Frozen.KH.StationaryOneLevelLocalization.SmoothZ
import PathLaws.Polymer.StationaryOneLevel.LocalizationSmooth

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal ContDiff

namespace PathLaws.StationaryOneLevel

theorem smooth_compact_bounds {β : PositiveReal} {φ : ℝ → ℝ} (hφ : is_mollifier φ)
    (ε : PositiveReal) (A L R : ℝ≥0) (hL : (A : ℝ) + 1 < L)
    (hR : tsupport φ ⊆ Icc (-(R : ℝ)) R) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : PolynomialModel β φ) (χ : SmoothCutoff M.val ε A),
    tsupport χ.val ⊆ Icc (-(2 * (L : ℝ))) (2 * L) → ∀ a : Icc (-(A : ℝ)) A,
      let S := compactMaximum M.val (2 * L + A + R * ⟨ε.val, ε.property.le⟩ + 2)
      smoothZ χ a (zeroTilt β) + (smoothZ χ a (zeroTilt β))⁻¹ ≤ C * Real.exp (C * S) ∧
      |smoothF χ a| ≤ C * (1 + S) ∧ ∀ t : ℝ, smoothDensity χ a t ≤ C * Real.exp (C * S) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.StationaryOneLevel.smooth_compact_bounds_provider hφ ε A L R hL hR
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.StationaryOneLevel

end
-- FROZEN_ANCHOR_SUFFIX_END
