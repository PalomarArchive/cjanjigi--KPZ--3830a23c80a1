-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.Algebra.Group.EvenFunction
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import PathLaws.Frozen.KH.StationaryOneLevelLocalization.CutoffScale
public import PathLaws.Frozen.KH.StationaryOneLevelLocalization.IsCutoffProfile
public import PathLaws.Frozen.KH.StationaryOneLevelLocalization.IsTerminalCutoff
public import PathLaws.Frozen.KH.StationaryOneLevelLocalization.ScaledCutoff
import PathLaws.Polymer.StationaryOneLevel.LocalizationAux

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal ContDiff

namespace PathLaws.StationaryOneLevel

theorem scaled_cutoff_properties (A : ℝ≥0) (χ : ℝ → ℝ) (hχ : is_cutoff_profile χ) :
    (∀ L : CutoffScale A, is_terminal_cutoff A (scaledCutoff χ L)) ∧
    (∀ r : ℝ, Monotone (fun L : CutoffScale A => scaledCutoff χ L r)) ∧
    (∀ r : ℝ, Tendsto (fun L : CutoffScale A => scaledCutoff χ L r)
      (Filter.comap Subtype.val atTop) (𝓝 1)) ∧
    ∃ C : ℝ, ∀ (L : CutoffScale A) (r : ℝ), |deriv (scaledCutoff χ L) r| ≤ C / L.val :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.StationaryOneLevel.scaled_cutoff_properties_provider A χ hχ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.StationaryOneLevel

end
-- FROZEN_ANCHOR_SUFFIX_END
