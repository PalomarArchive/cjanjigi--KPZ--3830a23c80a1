-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.WithDensity
public import PathLaws.Frozen.KH.StationaryOneLevel.IsMollifier
public import PathLaws.Frozen.KH.StationaryOneLevel.PositiveReal
public import PathLaws.Frozen.KH.StationaryOneLevel.SlopeIntegrand
public import PathLaws.Frozen.KH.StationaryOneLevel.SmoothingIntegrand
import PathLaws.Polymer.StationaryOneLevel.BasicAux

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal

namespace PathLaws.StationaryOneLevel

theorem continuous_mollification (φ : ℝ → ℝ) (hφ : is_mollifier φ) (ε : PositiveReal) :
    (∀ (B : Fin 2 → C(ℝ, ℝ)) (i : Fin 2) (t : ℝ),
      Integrable (smoothingIntegrand φ ε (fun j u => B j u) i t) ∧
      Integrable (slopeIntegrand φ ε (fun j u => B j u) i t)) ∧
    Continuous (fun z : (Fin 2 → C(ℝ, ℝ)) × ℝ =>
      fun i => ∫ r, smoothingIntegrand φ ε (fun j u => z.1 j u) i z.2 r) ∧
    Continuous (fun z : (Fin 2 → C(ℝ, ℝ)) × ℝ =>
      fun i => ∫ r, slopeIntegrand φ ε (fun j u => z.1 j u) i z.2 r) ∧
    ∀ (B : Fin 2 → C(ℝ, ℝ)) (i : Fin 2) (t : ℝ),
      HasDerivAt (fun u => ∫ r, smoothingIntegrand φ ε (fun j v => B j v) i u r)
        (∫ r, slopeIntegrand φ ε (fun j v => B j v) i t r) t :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.StationaryOneLevel.continuous_mollification_provider φ hφ ε
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.StationaryOneLevel

end
-- FROZEN_ANCHOR_SUFFIX_END
