-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GaussianAnalysis.Mollifier.Real

@[expose] public section

noncomputable section

open Set MeasureTheory
open scoped Convolution Topology ENNReal ContDiff

namespace GaussianAnalysis.RealMollifier

theorem covariancePrimitive_scaling (φ : RealMollifier) (ε : {a : ℝ // 0 < a}) (d : ℝ) :
    IntervalIntegrable (φ.toFun ⋆ φ.toFun) volume 0 (d / (ε : ℝ)) ∧
    φ.covariancePrimitive ε d =
      ∫ v in 0..(d / (ε : ℝ)), (φ.toFun ⋆ φ.toFun) v :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact GaussianAnalysis.RealMollifier.covariancePrimitive_scaling_provider φ ε d
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end GaussianAnalysis.RealMollifier

end
-- FROZEN_ANCHOR_SUFFIX_END
