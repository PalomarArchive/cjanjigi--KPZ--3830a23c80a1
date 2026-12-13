-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GaussianAnalysis.Frozen.KH.ExponentialMixture.BoundedKernel
public import GaussianAnalysis.Frozen.KH.ExponentialMixture.Density
public import GaussianAnalysis.Frozen.KH.ExponentialMixture.Family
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

theorem quotient_hasDerivAt
    {T : Type*} [MeasurableSpace T] {ν : Measure T} (K : Family ν) (f : BoundedKernel T) (b : ℝ) :
    (∀ c : ℝ, Integrable (fun t => f.val t * density K c t) ν) ∧
    Integrable (fun t => K.val.val t * density K b t) ν ∧
    Integrable (fun t => f.val t * K.val.val t * density K b t) ν ∧
    HasDerivAt (fun c => ∫ t, f.val t * density K c t ∂ν)
      ((∫ t, f.val t * K.val.val t * density K b t ∂ν) -
        (∫ t, f.val t * density K b t ∂ν) *
          (∫ t, K.val.val t * density K b t ∂ν)) b :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact GaussianAnalysis.ExponentialMixture.quotient_hasDerivAt_provider K f b
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end GaussianAnalysis.ExponentialMixture

end
-- FROZEN_ANCHOR_SUFFIX_END
