-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GaussianAnalysis.Frozen.BI.A1Mollifier.OrientedIntervalTest
public import GaussianAnalysis.Frozen.BI.A4DirectionalIBP.UnitDirection
public import GaussianAnalysis.Frozen.KH.ExponentialMixture.Noise
public import GaussianAnalysis.Isonormal.Defs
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

theorem continuous_residual {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (W : Noise → Ω → ℝ) (hW : IsIsonormalProcess P W)
    (B : Fin 2 → Ω → C(ℝ, ℝ))
    (hB : ∀ i t, ∀ᵐ s ∂P, W (PiLp.single 2 i (orientedIntervalTest t)) s = B i s t)
    (g : {g : Noise // g ≠ 0}) :
    ∃ d : Fin 2 → C(ℝ, ℝ),
      (∀ i u, d i u = inner ℝ (orientedIntervalTest u) (unitDirection g i)) ∧
      (∀ i u, |d i u| ≤ Real.sqrt |u|) ∧
      ProbabilityTheory.IndepFun (W (unitDirection g))
        (fun s i => B i s - W (unitDirection g) s • d i) P :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact GaussianAnalysis.OneJumpLocalization.continuous_residual_provider P W hW B hB g
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end GaussianAnalysis.OneJumpLocalization

end
-- FROZEN_ANCHOR_SUFFIX_END
