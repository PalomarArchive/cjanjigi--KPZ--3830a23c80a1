-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GaussianAnalysis.Frozen.KH.ExponentialMixture.BoundedGradientTest
public import GaussianAnalysis.Frozen.KH.ExponentialMixture.HasMalliavinDerivative
public import GaussianAnalysis.Frozen.KH.ExponentialMixture.TestPartial
public import GaussianAnalysis.Isonormal.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Prod
import GaussianAnalysis.Exponential.CylindricalSobolevComposition

@[expose] public section

open MeasureTheory Filter
open scoped Topology ENNReal ContDiff

namespace GaussianAnalysis.GaussianSobolev

theorem chain {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [MeasurableSpace Ω] (P : Measure Ω) (W : H → Ω → ℝ)
    (hW : IsIsonormalProcess P W) {m : ℕ} (f : Fin m → Ω → ℝ) (D : Fin m → Ω → H)
    (hf : ∀ j, has_malliavin_derivative P W (f j) (D j)) (test : BoundedGradientTest m) :
    has_malliavin_derivative P W (fun sample => test.val (fun j => f j sample))
      (fun sample => ∑ j, testPartial test j (fun i => f i sample) • D j sample) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact GaussianAnalysis.GaussianSobolev.chain_provider P W hW f D hf test
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end GaussianAnalysis.GaussianSobolev

end
-- FROZEN_ANCHOR_SUFFIX_END
