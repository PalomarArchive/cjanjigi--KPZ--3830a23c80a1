-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GaussianAnalysis.Frozen.KH.ExponentialMixture.CornerTest
public import GaussianAnalysis.Frozen.KH.ExponentialMixture.CornerVerticalPartial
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

namespace GaussianAnalysis

theorem corner_vertical_derivative_bound {p m : ℕ} (f : CornerTest p m) (b : ℝ) :
    ∃ C : ℝ, ∀ z, |b * z.2 * cornerVerticalPartial f z| ≤ C :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact GaussianAnalysis.corner_vertical_derivative_bound_provider f b
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end GaussianAnalysis

end
-- FROZEN_ANCHOR_SUFFIX_END
