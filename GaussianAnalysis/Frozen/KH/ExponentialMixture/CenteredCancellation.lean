-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GaussianAnalysis.Frozen.BI.A1Mollifier.RealMollifier
public import GaussianAnalysis.Frozen.KH.ExponentialMixture.Profile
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

theorem centered_cancellation (φ : RealMollifier) (ε : {r : ℝ // 0 < r})
    (q : Measure ℝ) [IsProbabilityMeasure q] (x : ℝ) (i : Fin 2) :
    (∀ z, Integrable (fun s => profile φ ε x i s z) q) ∧
    (∀ t, Integrable (fun z => (profile φ ε x i t z -
      ∫ s, profile φ ε x i s z ∂q) * spatialProfile φ ε x i t z)) ∧
    Integrable (fun t => ∫ z, (profile φ ε x i t z -
      ∫ s, profile φ ε x i s z ∂q) * spatialProfile φ ε x i t z) q ∧
    (∫ t, (∫ z, (profile φ ε x i t z - ∫ s, profile φ ε x i s z ∂q) *
      spatialProfile φ ε x i t z) ∂q) = 0 :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact GaussianAnalysis.OneJumpLocalization.centered_cancellation_provider φ ε q x i
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end GaussianAnalysis.OneJumpLocalization

end
-- FROZEN_ANCHOR_SUFFIX_END
