-- FROZEN_ANCHOR_PREFIX_BEGIN
module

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

theorem density_hasDerivAt {T : Type*} [MeasurableSpace T] {ν : Measure T} (K : Family ν) (b : ℝ) (t : T) :
    Integrable (fun u => K.val.val u * density K b u) ν ∧
      HasDerivAt (fun c => density K c t)
        (density K b t * (K.val.val t - ∫ u, K.val.val u * density K b u ∂ν)) b :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact GaussianAnalysis.ExponentialMixture.density_hasDerivAt_provider K b t
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end GaussianAnalysis.ExponentialMixture

end
-- FROZEN_ANCHOR_SUFFIX_END
