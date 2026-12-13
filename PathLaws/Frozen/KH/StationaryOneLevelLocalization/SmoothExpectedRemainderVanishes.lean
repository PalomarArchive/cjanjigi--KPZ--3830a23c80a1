-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.Algebra.Group.EvenFunction
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import PathLaws.Frozen.BI.P2TwoSided.IsTwoSidedBrownianReal
public import PathLaws.Frozen.KH.StationaryOneLevel.Envelope
public import PathLaws.Frozen.KH.StationaryOneLevel.IsMollifier
public import PathLaws.Frozen.KH.StationaryOneLevel.OriginalPath
public import PathLaws.Frozen.KH.StationaryOneLevel.PolynomialModel
public import PathLaws.Frozen.KH.StationaryOneLevel.PositiveReal
public import PathLaws.Frozen.KH.StationaryOneLevelLocalization.CutoffScale
public import PathLaws.Frozen.KH.StationaryOneLevelLocalization.IsCutoffProfile
public import PathLaws.Frozen.KH.StationaryOneLevelLocalization.ScaledCutoff
public import PathLaws.Frozen.KH.StationaryOneLevelLocalization.SmoothCutoff
public import PathLaws.Frozen.KH.StationaryOneLevelLocalization.SmoothRemainder
import PathLaws.Polymer.StationaryOneLevel.LocalizationSmooth

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal ContDiff

namespace PathLaws.StationaryOneLevel

theorem smooth_expected_remainder_vanishes {β : PositiveReal} {φ : ℝ → ℝ} (hφ : is_mollifier φ)
    (P : Measure (PolynomialModel β φ)) [IsProbabilityMeasure P]
    (hB : ∀ i, PathLaws.IsTwoSidedBrownianReal (fun M => originalPath M.val i) P)
    (ε : PositiveReal) (A : ℝ≥0) (χ : ℝ → ℝ) (hχ : is_cutoff_profile χ)
    (cut : (M : PolynomialModel β φ) → CutoffScale A → SmoothCutoff M.val ε A)
    (hcut : ∀ M L, (cut M L).val = scaledCutoff χ L) (a : Icc (-(A : ℝ)) A)
    (T : CutoffScale A → PolynomialModel β φ → ℝ) (hTm : ∀ L, AEMeasurable (T L) P)
    (hTb : ∃ C : ℝ, ∀ L, ∀ᵐ M ∂P, |T L M| ≤ C * (1 + envelope M ^ 4)) :
    (∀ M, Tendsto (fun L => smoothRemainder (cut M L) a) (Filter.comap Subtype.val atTop) (𝓝 0)) ∧
    (∀ L, Integrable (fun M => T L M * smoothRemainder (cut M L) a) P) ∧
    Tendsto (fun L => ∫ M, T L M * smoothRemainder (cut M L) a ∂P)
      (Filter.comap Subtype.val atTop) (𝓝 0) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.StationaryOneLevel.smooth_expected_remainder_vanishes_provider hφ P hB ε A χ hχ cut hcut a T hTm hTb
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.StationaryOneLevel

end
-- FROZEN_ANCHOR_SUFFIX_END
