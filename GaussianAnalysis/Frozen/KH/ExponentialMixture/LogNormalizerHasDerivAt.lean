-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GaussianAnalysis.Frozen.KH.ExponentialMixture.Density
public import GaussianAnalysis.Frozen.KH.ExponentialMixture.Family
public import GaussianAnalysis.Frozen.KH.ExponentialMixture.Normalizer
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

theorem log_normalizer_hasDerivAt {T : Type*} [MeasurableSpace T] {ν : Measure T} (K : Family ν) (b : ℝ) :
    Integrable (fun t => K.val.val t * density K b t) ν ∧
      HasDerivAt (fun c => Real.log (normalizer K c))
        (∫ t, K.val.val t * density K b t ∂ν) b :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact GaussianAnalysis.ExponentialMixture.log_normalizer_hasDerivAt_provider K b
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end GaussianAnalysis.ExponentialMixture

end
-- FROZEN_ANCHOR_SUFFIX_END
