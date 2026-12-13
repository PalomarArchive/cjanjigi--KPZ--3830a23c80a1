-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GaussianAnalysis.Frozen.KH.ExponentialMixture.BoundedKernel
public import GaussianAnalysis.Frozen.KH.ExponentialMixture.MixtureDomain
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Prod
import GaussianAnalysis.Exponential.Mixture

@[expose] public section

open MeasureTheory Filter
open scoped Topology ENNReal ContDiff

namespace GaussianAnalysis.ExponentialMixture

theorem bounded_kernel_domain {T : Type*} [MeasurableSpace T] (ν : Measure T) [IsProbabilityMeasure ν]
    (k : BoundedKernel T) : mixture_domain ν k.val :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact GaussianAnalysis.ExponentialMixture.bounded_kernel_domain_provider ν k
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end GaussianAnalysis.ExponentialMixture

end
-- FROZEN_ANCHOR_SUFFIX_END
