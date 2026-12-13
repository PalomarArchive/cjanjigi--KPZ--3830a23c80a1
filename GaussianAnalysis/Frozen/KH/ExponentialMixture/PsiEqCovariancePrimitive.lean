-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GaussianAnalysis.Frozen.BI.A1Mollifier.RealMollifier
public import GaussianAnalysis.Frozen.KH.ExponentialMixture.Psi
public import GaussianAnalysis.Mollifier.Real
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

theorem psi_eq_covariancePrimitive (φ : RealMollifier) (ε : {r : ℝ // 0 < r}) :
    psi φ ε = φ.covariancePrimitive ε :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact GaussianAnalysis.psi_eq_covariancePrimitive_provider φ ε
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end GaussianAnalysis

end
-- FROZEN_ANCHOR_SUFFIX_END
