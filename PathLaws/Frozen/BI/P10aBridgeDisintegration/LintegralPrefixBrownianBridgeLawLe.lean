-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Brownian.BridgeDisintegration

@[expose] public section

namespace PathLaws

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

theorem lintegral_prefix_brownianBridgeLaw_le
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun u w => w u) (W : Measure C(ℝ≥0, ℝ)))
    (v T a : ℝ≥0) (hv : 0 < v)
    (hT : (0 : ℝ) < (T : ℝ)) (ha : a < T)
    (F : C(Set.Icc (0 : ℝ) (a : ℝ), ℝ) → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ X, F (prefixPath ha.le X)
      ∂(brownianBridgeLaw hT 0 0
        (scaledPathLaw v W) : Measure C(Set.Icc (0 : ℝ) (T : ℝ), ℝ))) ≤
    ENNReal.ofReal
      (Real.sqrt ((T : ℝ) / ((T - a : ℝ≥0) : ℝ))) *
      (∫⁻ w, F (brownianSegment a 0 w)
        ∂(scaledPathLaw v W : Measure C(ℝ≥0, ℝ))) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.lintegral_prefix_brownianBridgeLaw_le_provider W hW v T a hv hT ha F hF
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws

end
-- FROZEN_ANCHOR_SUFFIX_END
