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
import GaussianAnalysis.Exponential.CylindricalSobolevCore

@[expose] public section

open MeasureTheory Filter
open scoped Topology ENNReal ContDiff

namespace GaussianAnalysis.GaussianSobolev

theorem gaussian_ibp
    {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace Ω] (P : Measure Ω) (W : H → Ω → ℝ)
    (hW : IsIsonormalProcess P W) (F : Ω → ℝ) (DF : Ω → H)
    (hF : has_malliavin_derivative P W F DF) (h : H) :
    Integrable (fun sample => F sample * W h sample) P ∧
      Integrable (fun sample => inner ℝ (DF sample) h) P ∧
      (∫ sample, F sample * W h sample ∂P) = ∫ sample, inner ℝ (DF sample) h ∂P :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact GaussianAnalysis.GaussianSobolev.gaussian_ibp_provider P W hW F DF hF h
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end GaussianAnalysis.GaussianSobolev

end
-- FROZEN_ANCHOR_SUFFIX_END
