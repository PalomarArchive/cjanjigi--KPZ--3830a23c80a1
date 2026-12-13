-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GaussianAnalysis.Operators.SpatialConvolutionAux

@[expose] public section

noncomputable section

open Set MeasureTheory Filter
open scoped Convolution Topology ENNReal ContDiff

namespace GaussianAnalysis

theorem realL2Translation_properties (f : Lp ℝ 2 (volume : Measure ℝ)) :
    (∀ v, (realL2Translation v f : ℝ → ℝ) =ᵐ[volume]
      fun x => f (x - v)) ∧
    Continuous (fun v : ℝ => realL2Translation v f) ∧
    realL2Translation 0 f = f ∧
    (∀ u v, realL2Translation u (realL2Translation v f) =
      realL2Translation (u + v) f) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact GaussianAnalysis.realL2Translation_properties_provider f
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end GaussianAnalysis

end
-- FROZEN_ANCHOR_SUFFIX_END
