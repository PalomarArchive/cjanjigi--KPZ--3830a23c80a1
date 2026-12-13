-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.WithDensity
public import PathLaws.Frozen.KH.StationaryOneLevel.Envelope
public import PathLaws.Frozen.KH.StationaryOneLevel.EnvironmentAtScale
public import PathLaws.Frozen.KH.StationaryOneLevel.Hamiltonian
public import PathLaws.Frozen.KH.StationaryOneLevel.IsMollifier
public import PathLaws.Frozen.KH.StationaryOneLevel.Noise
public import PathLaws.Frozen.KH.StationaryOneLevel.PolynomialModel
public import PathLaws.Frozen.KH.StationaryOneLevel.PositiveReal
public import PathLaws.Frozen.KH.StationaryOneLevel.Tilt
import PathLaws.Polymer.StationaryOneLevel.Basic

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal

namespace PathLaws.StationaryOneLevel

theorem weighted_spatial_tail {β : PositiveReal} {φ : ℝ → ℝ} (hφ : is_mollifier φ)
    (ε : PositiveReal) (K : Set ℝ) (hK : IsCompact K) (ℓ : Tilt β) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : PolynomialModel β φ) (a : ℝ), a ∈ K → ∀ t : ℝ, 0 ≤ t →
      Real.exp (ℓ.val * t + β.val * (hamiltonian (environment M.val ⟨ε.val, ε.property.le⟩) a 0 t - t)) *
        (1 + |noise M.val ε 0 (a + t) - noise M.val ε 0 a + noise M.val ε 1 (a + t)|) ≤
      C * (1 + envelope M) * Real.exp (C * envelope M + C * envelope M ^ 4) *
        (1 + t ^ (3 / 4 : ℝ)) * Real.exp (-(β.val - ℓ.val) * t / 2) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.StationaryOneLevel.weighted_spatial_tail_provider hφ ε K hK ℓ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.StationaryOneLevel

end
-- FROZEN_ANCHOR_SUFFIX_END
