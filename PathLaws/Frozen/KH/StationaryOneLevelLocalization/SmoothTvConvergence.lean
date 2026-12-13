-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.Algebra.Group.EvenFunction
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import PathLaws.Frozen.KH.StationaryOneLevel.Density
public import PathLaws.Frozen.KH.StationaryOneLevel.FullCutoff
public import PathLaws.Frozen.KH.StationaryOneLevel.IsMollifier
public import PathLaws.Frozen.KH.StationaryOneLevel.PolynomialModel
public import PathLaws.Frozen.KH.StationaryOneLevel.PositiveReal
public import PathLaws.Frozen.KH.StationaryOneLevel.Reference
public import PathLaws.Frozen.KH.StationaryOneLevel.Z
public import PathLaws.Frozen.KH.StationaryOneLevel.ZeroTilt
public import PathLaws.Frozen.KH.StationaryOneLevelLocalization.CutoffScale
public import PathLaws.Frozen.KH.StationaryOneLevelLocalization.IsCutoffProfile
public import PathLaws.Frozen.KH.StationaryOneLevelLocalization.ScaledCutoff
public import PathLaws.Frozen.KH.StationaryOneLevelLocalization.SmoothCutoff
public import PathLaws.Frozen.KH.StationaryOneLevelLocalization.SmoothDensity
public import PathLaws.Frozen.KH.StationaryOneLevelLocalization.SmoothZ
import PathLaws.Polymer.StationaryOneLevel.Localization

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal ContDiff

namespace PathLaws.StationaryOneLevel

theorem smooth_tv_convergence {β : PositiveReal} {φ : ℝ → ℝ} (hφ : is_mollifier φ)
    (ε : PositiveReal) (A : ℝ≥0) (χ : ℝ → ℝ) (hχ : is_cutoff_profile χ)
    (cut : (M : PolynomialModel β φ) → CutoffScale A → SmoothCutoff M.val ε A)
    (hcut : ∀ M L, (cut M L).val = scaledCutoff χ L) (M : PolynomialModel β φ)
    (a : Icc (-(A : ℝ)) A) :
    (∀ L, Integrable (fun t => |smoothDensity (cut M L) a t -
      density M.val ⟨ε.val, ε.property.le⟩ a 0 fullCutoff (zeroTilt β) t|) (reference β 0) ∧
      (∫ t, |smoothDensity (cut M L) a t - density M.val ⟨ε.val, ε.property.le⟩ a 0
        fullCutoff (zeroTilt β) t| ∂reference β 0) ≤
      2 * (1 - smoothZ (cut M L) a (zeroTilt β) / Z M.val ⟨ε.val, ε.property.le⟩ a 0)) ∧
    Tendsto (fun L => ∫ t, |smoothDensity (cut M L) a t - density M.val ⟨ε.val, ε.property.le⟩ a 0
      fullCutoff (zeroTilt β) t| ∂reference β 0) (Filter.comap Subtype.val atTop) (𝓝 0) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.StationaryOneLevel.smooth_tv_convergence_provider hφ ε A χ hχ cut hcut M a
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.StationaryOneLevel

end
-- FROZEN_ANCHOR_SUFFIX_END
