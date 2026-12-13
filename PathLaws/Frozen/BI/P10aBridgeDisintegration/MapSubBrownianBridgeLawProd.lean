-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Brownian.BridgeDisintegration

@[expose] public section

namespace PathLaws

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

theorem map_sub_brownianBridgeLaw_prod
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun u w => w u) (W : Measure C(ℝ≥0, ℝ)))
    (v₁ v₂ T : ℝ≥0) (hT : (0 : ℝ) < (T : ℝ))
    (x₁ y₁ x₂ y₂ : ℝ) :
    ((brownianBridgeLaw hT x₁ y₁
        (scaledPathLaw v₁ W) : Measure C(Set.Icc (0 : ℝ) (T : ℝ), ℝ)).prod
      (brownianBridgeLaw hT x₂ y₂
        (scaledPathLaw v₂ W) : Measure C(Set.Icc (0 : ℝ) (T : ℝ), ℝ))).map
          (fun X : C(Set.Icc (0 : ℝ) (T : ℝ), ℝ) × C(Set.Icc (0 : ℝ) (T : ℝ), ℝ) => X.2 - X.1) =
    (brownianBridgeLaw hT (x₂ - x₁) (y₂ - y₁)
      (scaledPathLaw (v₁ + v₂) W) : Measure C(Set.Icc (0 : ℝ) (T : ℝ), ℝ)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.map_sub_brownianBridgeLaw_prod_provider W hW v₁ v₂ T hT x₁ y₁ x₂ y₂
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws

end
-- FROZEN_ANCHOR_SUFFIX_END
