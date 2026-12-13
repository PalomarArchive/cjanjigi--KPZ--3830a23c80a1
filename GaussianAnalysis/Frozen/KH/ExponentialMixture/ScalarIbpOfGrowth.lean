-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.Probability.Distributions.Gaussian.Real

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

theorem scalar_ibp_of_growth (f : ℝ → ℝ) (hf : ContDiff ℝ 1 f)
    (hb : ∃ C A : ℝ, ∀ r, |f r| + |deriv f r| ≤ C * (1 + |r|) * Real.exp (A * |r|)) :
    Integrable f (ProbabilityTheory.gaussianReal 0 1) ∧
    Integrable (deriv f) (ProbabilityTheory.gaussianReal 0 1) ∧
    Integrable (fun r => r * f r) (ProbabilityTheory.gaussianReal 0 1) ∧
    (∫ r, r * f r ∂ProbabilityTheory.gaussianReal 0 1) =
      ∫ r, deriv f r ∂ProbabilityTheory.gaussianReal 0 1 :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact GaussianAnalysis.OneJumpLocalization.scalar_ibp_of_growth_provider f hf hb
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end GaussianAnalysis.OneJumpLocalization

end
-- FROZEN_ANCHOR_SUFFIX_END
