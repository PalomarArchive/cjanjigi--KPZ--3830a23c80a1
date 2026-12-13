-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.WithDensity
public import PathLaws.Frozen.KH.StationaryOneLevel.EnvironmentAtScale
public import PathLaws.Frozen.KH.StationaryOneLevel.Model
public import PathLaws.Frozen.KH.StationaryOneLevel.Partition
public import PathLaws.Frozen.KH.StationaryOneLevel.PositiveReal
public import PathLaws.Frozen.KH.StationaryOneLevel.Reference
public import PathLaws.Frozen.KH.StationaryOneLevel.Tilt
public import PathLaws.Frozen.KH.StationaryOneLevel.Truncation
public import PathLaws.Frozen.KH.StationaryOneLevel.Weight
import PathLaws.Polymer.StationaryOneLevel.BasicAux

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal

namespace PathLaws.StationaryOneLevel

theorem partition_pos {β : PositiveReal} {φ : ℝ → ℝ} (M : Model β φ) (ε : ℝ≥0) (x : ℝ) (k : Fin 2)
    (R : Truncation) (ℓ : Tilt β) :
    Integrable (weight β (environment M ε) x k R ℓ) (reference β k) ∧
      0 < partition M ε x k R ℓ :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.StationaryOneLevel.partition_pos_provider M ε x k R ℓ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.StationaryOneLevel

end
-- FROZEN_ANCHOR_SUFFIX_END
