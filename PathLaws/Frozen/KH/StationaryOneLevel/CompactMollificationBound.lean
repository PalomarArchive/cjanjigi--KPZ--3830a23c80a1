-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.WithDensity
public import PathLaws.Frozen.KH.StationaryOneLevel.CompactMaximum
public import PathLaws.Frozen.KH.StationaryOneLevel.EnvironmentAtScale
public import PathLaws.Frozen.KH.StationaryOneLevel.IsMollifier
public import PathLaws.Frozen.KH.StationaryOneLevel.Model
public import PathLaws.Frozen.KH.StationaryOneLevel.Noise
public import PathLaws.Frozen.KH.StationaryOneLevel.PositiveReal
import PathLaws.Polymer.StationaryOneLevel.Basic

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal

namespace PathLaws.StationaryOneLevel

theorem compact_mollification_bound (φ : ℝ → ℝ) (hφ : is_mollifier φ) (ε : PositiveReal)
    (R : ℝ≥0) (hR : tsupport φ ⊆ Icc (-(R : ℝ)) R) :
    ∃ C : ℝ, 0 < C ∧ ∀ (β : PositiveReal) (M : Model β φ) (T : ℝ≥0) (i : Fin 2) (t : ℝ),
      |t| ≤ T → |environment M ⟨ε.val, ε.property.le⟩ i t| + |noise M ε i t| ≤
        C * compactMaximum M (T + R * ⟨ε.val, ε.property.le⟩) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.StationaryOneLevel.compact_mollification_bound_provider φ hφ ε R hR
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.StationaryOneLevel

end
-- FROZEN_ANCHOR_SUFFIX_END
