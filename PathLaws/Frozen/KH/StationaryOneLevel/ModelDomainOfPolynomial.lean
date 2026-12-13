-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.WithDensity
public import PathLaws.Frozen.KH.StationaryOneLevel.Environment
public import PathLaws.Frozen.KH.StationaryOneLevel.IsMollifier
public import PathLaws.Frozen.KH.StationaryOneLevel.ModelDomain
public import PathLaws.Frozen.KH.StationaryOneLevel.PositiveReal
import PathLaws.Polymer.StationaryOneLevel.ModelDomain

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal

namespace PathLaws.StationaryOneLevel

theorem model_domain_of_polynomial (β : PositiveReal) (φ : ℝ → ℝ) (hφ : is_mollifier φ)
    (B : Environment) (hB : ∀ i, Continuous (B i)) (m : ℝ) (hm : 1 ≤ m)
    (hb : ∀ i t, |B i t| ≤ m * (1 + |t| ^ (3 / 4 : ℝ))) :
    model_domain β φ B :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.StationaryOneLevel.model_domain_of_polynomial_provider β φ hφ B hB m hm hb
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.StationaryOneLevel

end
-- FROZEN_ANCHOR_SUFFIX_END
