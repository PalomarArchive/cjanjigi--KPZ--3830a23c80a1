-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Brownian.BridgeDisintegration

@[expose] public section

namespace PathLaws

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

theorem integral_brownian_endpoint_disintegration
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun u w => w u) (W : Measure C(ℝ≥0, ℝ)))
    (v T : ℝ≥0) (hv : 0 < v)
    (hT : (0 : ℝ) < (T : ℝ)) (x : ℝ)
    (F : C(Set.Icc (0 : ℝ) (T : ℝ), ℝ) → ℝ) (hF : Measurable F)
    (hFi : Integrable (fun w => F (brownianSegment T x w))
      (scaledPathLaw v W : Measure C(ℝ≥0, ℝ))) :
    (∀ᵐ y ∂gaussianReal x (v * T),
      Integrable F
        (brownianBridgeLaw hT x y
          (scaledPathLaw v W) : Measure C(Set.Icc (0 : ℝ) (T : ℝ), ℝ))) ∧
    Integrable (fun y : ℝ =>
      gaussianPDFReal x (v * T) y *
        (∫ X, F X
          ∂(brownianBridgeLaw hT x y
            (scaledPathLaw v W) : Measure C(Set.Icc (0 : ℝ) (T : ℝ), ℝ)))) volume ∧
    (∫ w, F (brownianSegment T x w)
      ∂(scaledPathLaw v W : Measure C(ℝ≥0, ℝ))) =
    ∫ y : ℝ, gaussianPDFReal x (v * T) y *
      (∫ X, F X
        ∂(brownianBridgeLaw hT x y
          (scaledPathLaw v W) : Measure C(Set.Icc (0 : ℝ) (T : ℝ), ℝ))) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.integral_brownian_endpoint_disintegration_provider W hW v T hv hT x F hF hFi
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws

end
-- FROZEN_ANCHOR_SUFFIX_END
