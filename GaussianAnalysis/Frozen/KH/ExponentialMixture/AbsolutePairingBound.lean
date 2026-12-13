-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GaussianAnalysis.Frozen.BI.A1Mollifier.RealMollifier
public import GaussianAnalysis.Frozen.KH.ExponentialMixture.LevelProfile
public import GaussianAnalysis.Frozen.KH.ExponentialMixture.SpatialProfile
public import GaussianAnalysis.Mollifier.Real
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Prod
import GaussianAnalysis.Exponential.OneJumpLocalization

@[expose] public section

open MeasureTheory Filter
open scoped Topology ENNReal ContDiff

namespace GaussianAnalysis.OneJumpLocalization

theorem absolute_pairing_bound (φ : RealMollifier) (ε : {r : ℝ // 0 < r})
    (q : Measure ℝ) [IsProbabilityMeasure q] (x y t : ℝ) (k : Fin 2) :
    (∀ s i, Integrable (fun z => |levelProfile φ ε y k i s z * spatialProfile φ ε x i t z|)) ∧
    Integrable (fun s => ∑ i, ∫ z, |levelProfile φ ε y k i s z * spatialProfile φ ε x i t z|) q ∧
    (∫ s, (∑ i, ∫ z, |levelProfile φ ε y k i s z * spatialProfile φ ε x i t z|) ∂q) ≤ 3 :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact GaussianAnalysis.OneJumpLocalization.absolute_pairing_bound_provider φ ε q x y t k
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end GaussianAnalysis.OneJumpLocalization

end
-- FROZEN_ANCHOR_SUFFIX_END
