-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.WithDensity
public import PathLaws.Frozen.BI.P2TwoSided.IsTwoSidedBrownianReal
public import PathLaws.Frozen.KH.StationaryOneLevel.Envelope
public import PathLaws.Frozen.KH.StationaryOneLevel.OriginalPath
public import PathLaws.Frozen.KH.StationaryOneLevel.PolynomialModel
public import PathLaws.Frozen.KH.StationaryOneLevel.PositiveReal
import PathLaws.Polymer.StationaryOneLevel.Basic

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal

namespace PathLaws.StationaryOneLevel

theorem envelope_moments {β : PositiveReal} {φ : ℝ → ℝ}
    (P : Measure (PolynomialModel β φ)) [IsProbabilityMeasure P]
    (hB : ∀ i, PathLaws.IsTwoSidedBrownianReal (fun M => originalPath M.val i) P)
    (q c : ℝ) (hq : 0 ≤ q) (hc : 0 ≤ c) :
    Integrable (fun M => (1 + envelope M) ^ q * Real.exp (c * envelope M)) P :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.StationaryOneLevel.envelope_moments_provider P hB q c hq hc
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.StationaryOneLevel

end
-- FROZEN_ANCHOR_SUFFIX_END
