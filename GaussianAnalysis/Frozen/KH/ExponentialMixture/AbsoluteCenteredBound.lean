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

theorem absolute_centered_bound (φ : RealMollifier) (ε : {r : ℝ // 0 < r})
    (q : Measure ℝ) [IsProbabilityMeasure q] (x t : ℝ) :
    (∀ z i, Integrable (fun s => profile φ ε x i s z) q) ∧
    (∀ i, Integrable (fun z => |(profile φ ε x i t z -
      ∫ s, profile φ ε x i s z ∂q) * spatialProfile φ ε x i t z|)) ∧
    (∑ i, ∫ z, |(profile φ ε x i t z - ∫ s, profile φ ε x i s z ∂q) *
      spatialProfile φ ε x i t z|) ≤ 6 :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact GaussianAnalysis.OneJumpLocalization.absolute_centered_bound_provider φ ε q x t
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end GaussianAnalysis.OneJumpLocalization

end
-- FROZEN_ANCHOR_SUFFIX_END
