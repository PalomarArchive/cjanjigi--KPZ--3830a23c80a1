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
public import PathLaws.Frozen.KH.StationaryOneLevelLocalization.SmoothCutoff
public import PathLaws.Frozen.KH.StationaryOneLevelLocalization.SmoothQ
public import PathLaws.Frozen.KH.StationaryOneLevelLocalization.SmoothRemainder
public import PathLaws.Frozen.KH.StationaryOneLevelLocalization.Velocity
import PathLaws.Polymer.StationaryOneLevel.LocalizationSmooth

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal ContDiff

namespace PathLaws.StationaryOneLevel

theorem smooth_spatial_compact_bound {β : PositiveReal} {φ : ℝ → ℝ} (hφ : is_mollifier φ)
    (ε : PositiveReal) (A L R : ℝ≥0) (hL : (A : ℝ) + 1 < L)
    (hR : tsupport φ ⊆ Icc (-(R : ℝ)) R) (D : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : PolynomialModel β φ) (χ : SmoothCutoff M.val ε A),
      tsupport χ.val ⊆ Icc (-(2 * (L : ℝ))) (2 * L) →
      (∀ u, |deriv χ.val u| ≤ D) → ∀ a : Icc (-(A : ℝ)) A,
      Integrable (velocity M.val ε a) (smoothQ χ a) ∧
      let S := compactMaximum M.val (2 * L + A + R * ⟨ε.val, ε.property.le⟩ + 2)
      |(∫ t, velocity M.val ε a t ∂smoothQ χ a) + smoothRemainder χ a| ≤
        C * (1 + S) * Real.exp (C * S) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.StationaryOneLevel.smooth_spatial_compact_bound_provider hφ ε A L R hL hR D
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.StationaryOneLevel

end
-- FROZEN_ANCHOR_SUFFIX_END
