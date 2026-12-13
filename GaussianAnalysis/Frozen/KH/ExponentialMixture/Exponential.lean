-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GaussianAnalysis.Frozen.KH.ExponentialMixture.HasMalliavinDerivative
public import GaussianAnalysis.Isonormal.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Prod
import GaussianAnalysis.Exponential.CylindricalSobolev

@[expose] public section

open MeasureTheory Filter
open scoped Topology ENNReal ContDiff

namespace GaussianAnalysis.GaussianSobolev

theorem exponential {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [MeasurableSpace Ω] (P : Measure Ω) (W : H → Ω → ℝ)
    (hW : IsIsonormalProcess P W) (f : Ω → ℝ) (D : Ω → H)
    (hf : has_malliavin_derivative P W f D) (he : MemLp (fun s => Real.exp (f s)) 2 P)
    (hDe : MemLp (fun s => Real.exp (f s) • D s) 2 P) :
    has_malliavin_derivative P W (fun s => Real.exp (f s))
      (fun s => Real.exp (f s) • D s) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact GaussianAnalysis.GaussianSobolev.exponential_provider P W hW f D hf he hDe
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end GaussianAnalysis.GaussianSobolev

end
-- FROZEN_ANCHOR_SUFFIX_END
