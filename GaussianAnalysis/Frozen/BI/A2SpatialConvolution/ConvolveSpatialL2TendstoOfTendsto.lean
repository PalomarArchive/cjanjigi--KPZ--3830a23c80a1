-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GaussianAnalysis.Operators.SpatialConvolution

@[expose] public section

noncomputable section

open Set MeasureTheory Filter
open scoped Convolution Topology ENNReal ContDiff

namespace GaussianAnalysis.RealMollifier

theorem convolveSpatialL2_tendsto_of_tendsto {S : Type*} [MeasurableSpace S] (μ : Measure S) [SigmaFinite μ] (φ : RealMollifier) (n : ℕ)
    (F : {a : ℝ // 0 < a} → Lp ℝ 2 (μ.prod (volume : Measure (Fin n → ℝ))))
    (f : Lp ℝ 2 (μ.prod (volume : Measure (Fin n → ℝ))))
    (hF : Tendsto F (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 f)) :
    Tendsto (fun ε : {a : ℝ // 0 < a} => φ.convolveSpatialL2 μ n ε (F ε))
      (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 f) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact GaussianAnalysis.RealMollifier.convolveSpatialL2_tendsto_of_tendsto_provider μ φ n F f hF
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end GaussianAnalysis.RealMollifier

end
-- FROZEN_ANCHOR_SUFFIX_END
