-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.Algebra.Group.EvenFunction
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import PathLaws.Frozen.KH.StationaryOneLevel.F
public import PathLaws.Frozen.KH.StationaryOneLevel.IsMollifier
public import PathLaws.Frozen.KH.StationaryOneLevel.PolynomialModel
public import PathLaws.Frozen.KH.StationaryOneLevel.PositiveReal
public import PathLaws.Frozen.KH.StationaryOneLevel.Q
public import PathLaws.Frozen.KH.StationaryOneLevel.Z
public import PathLaws.Frozen.KH.StationaryOneLevel.ZeroTilt
public import PathLaws.Frozen.KH.StationaryOneLevelLocalization.CutoffScale
public import PathLaws.Frozen.KH.StationaryOneLevelLocalization.IsCutoffProfile
public import PathLaws.Frozen.KH.StationaryOneLevelLocalization.ScaledCutoff
public import PathLaws.Frozen.KH.StationaryOneLevelLocalization.SmoothCutoff
public import PathLaws.Frozen.KH.StationaryOneLevelLocalization.SmoothF
public import PathLaws.Frozen.KH.StationaryOneLevelLocalization.SmoothQ
public import PathLaws.Frozen.KH.StationaryOneLevelLocalization.SmoothZ
public import PathLaws.Frozen.KH.StationaryOneLevelLocalization.Velocity
import PathLaws.Polymer.StationaryOneLevel.Localization

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal ContDiff

namespace PathLaws.StationaryOneLevel

theorem smooth_cutoff_convergence {β : PositiveReal} {φ : ℝ → ℝ} (hφ : is_mollifier φ)
    (ε : PositiveReal) (A : ℝ≥0) (χ : ℝ → ℝ) (hχ : is_cutoff_profile χ)
    (cut : (M : PolynomialModel β φ) → CutoffScale A → SmoothCutoff M.val ε A)
    (hcut : ∀ M L, (cut M L).val = scaledCutoff χ L) (M : PolynomialModel β φ)
    (a : Icc (-(A : ℝ)) A) :
    Integrable (velocity M.val ε a) (Q M.val ⟨ε.val, ε.property.le⟩ a 0) ∧
    Tendsto (fun L => smoothZ (cut M L) a (zeroTilt β)) (Filter.comap Subtype.val atTop)
      (𝓝 (Z M.val ⟨ε.val, ε.property.le⟩ a 0)) ∧
    Tendsto (fun L => smoothF (cut M L) a) (Filter.comap Subtype.val atTop)
      (𝓝 (F M.val ⟨ε.val, ε.property.le⟩ a 0)) ∧
    Tendsto (fun L => ∫ t, velocity M.val ε a t ∂smoothQ (cut M L) a)
      (Filter.comap Subtype.val atTop)
      (𝓝 (∫ t, velocity M.val ε a t ∂Q M.val ⟨ε.val, ε.property.le⟩ a 0)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.StationaryOneLevel.smooth_cutoff_convergence_provider hφ ε A χ hχ cut hcut M a
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.StationaryOneLevel

end
-- FROZEN_ANCHOR_SUFFIX_END
