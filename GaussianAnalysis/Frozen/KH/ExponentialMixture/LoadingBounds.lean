-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GaussianAnalysis.Frozen.BI.A1Mollifier.RealMollifier
public import GaussianAnalysis.Frozen.KH.ExponentialMixture.EnergyTest
public import GaussianAnalysis.Frozen.KH.ExponentialMixture.SpatialTest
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

namespace GaussianAnalysis.OneJumpLocalization

theorem loading_bounds (φ : RealMollifier) (ε : {r : ℝ // 0 < r}) (x : ℝ) :
    Continuous (energyTest φ ε x 0) ∧ Continuous (spatialTest φ ε x) ∧
    (∀ t : ℝ, 0 ≤ t → ‖energyTest φ ε x 0 t‖ ^ 2 ≤ |x| + 2 * t) ∧
    (∀ t : ℝ, spatialTest φ ε x t ≠ 0 ∧
      ‖spatialTest φ ε x t‖ ≤ Real.sqrt 5 * ‖φ.slopeTest ε 0‖) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact GaussianAnalysis.OneJumpLocalization.loading_bounds_provider φ ε x
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end GaussianAnalysis.OneJumpLocalization

end
-- FROZEN_ANCHOR_SUFFIX_END
