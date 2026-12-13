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
import GaussianAnalysis.Exponential.CylindricalSobolevIntegral

@[expose] public section

open MeasureTheory Filter
open scoped Topology ENNReal ContDiff

namespace GaussianAnalysis.GaussianSobolev

theorem integral {H Ω T : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [MeasurableSpace Ω] [MeasurableSpace T]
    (P : Measure Ω) (W : H → Ω → ℝ) (hW : IsIsonormalProcess P W)
    (ν : Measure T) [IsFiniteMeasure ν] (f : T → Ω → ℝ) (D : T → Ω → H)
    (hf : ∀ᵐ t ∂ν, has_malliavin_derivative P W (f t) (D t))
    (hm : AEStronglyMeasurable (fun z : T × Ω => f z.1 z.2) (ν.prod P))
    (hDm : AEStronglyMeasurable (fun z : T × Ω => D z.1 z.2) (ν.prod P))
    (G : Ω → ℝ) (hG : MemLp G 2 P)
    (hb : ∀ᵐ z ∂ν.prod P, |f z.1 z.2| + ‖D z.1 z.2‖ ≤ G z.2) :
    (∀ᵐ sample ∂P, Integrable (fun t => f t sample) ν ∧ Integrable (fun t => D t sample) ν) ∧
    has_malliavin_derivative P W (fun sample => ∫ t, f t sample ∂ν)
      (fun sample => ∫ t, D t sample ∂ν) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact GaussianAnalysis.GaussianSobolev.integral_provider P W hW ν f D hf hm hDm G hG hb
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end GaussianAnalysis.GaussianSobolev

end
-- FROZEN_ANCHOR_SUFFIX_END
