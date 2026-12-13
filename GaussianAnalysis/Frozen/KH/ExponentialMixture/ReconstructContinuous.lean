-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GaussianAnalysis.Frozen.KH.ExponentialMixture.Reconstruct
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

namespace GaussianAnalysis.OneJumpLocalization

theorem reconstruct_continuous (d : Fin 2 → C(ℝ, ℝ)) :
    Continuous (fun z : ℝ × (Fin 2 → C(ℝ, ℝ)) => reconstruct d z.1 z.2) ∧
    Continuous (fun z : (ℝ × (Fin 2 → C(ℝ, ℝ))) × ℝ =>
      fun i => reconstruct d z.1.1 z.1.2 i z.2) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact GaussianAnalysis.OneJumpLocalization.reconstruct_continuous_provider d
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end GaussianAnalysis.OneJumpLocalization

end
-- FROZEN_ANCHOR_SUFFIX_END
