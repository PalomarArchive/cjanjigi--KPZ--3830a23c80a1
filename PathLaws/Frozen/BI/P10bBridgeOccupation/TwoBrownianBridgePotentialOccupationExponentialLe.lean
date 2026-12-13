-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Brownian.BridgeOccupation

@[expose] public section

namespace PathLaws

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

theorem two_brownianBridge_potentialOccupationExponential_le
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun v w => w v) (W : Measure C(ℝ≥0, ℝ)))
    (T : ℝ≥0) (hT : (0 : ℝ) < (T : ℝ)) (x y : ℝ)
    (V : ℝ → ℝ≥0) (hV : Measurable V)
    (hmass : (∫⁻ z : ℝ, (V z : ℝ≥0∞)) = 1) (α : ℝ≥0) :
    (∀ᵐ X ∂((brownianBridgeLaw hT x y W :
          Measure C(Set.Icc (0 : ℝ) (T : ℝ), ℝ)).prod
        (brownianBridgeLaw hT x y W :
          Measure C(Set.Icc (0 : ℝ) (T : ℝ), ℝ))),
      Integrable (fun v =>
        (V (intervalPathOnNonnegTime (X.2 - X.1) v) : ℝ))
        (occupationTimeMeasure T) ∧
      potentialOccupation V (intervalPathOnNonnegTime (X.2 - X.1)) ≠ ⊤) ∧
    (∫⁻ X, potentialOccupationExponential α V
        (intervalPathOnNonnegTime (X.2 - X.1))
      ∂((brownianBridgeLaw hT x y W :
          Measure C(Set.Icc (0 : ℝ) (T : ℝ), ℝ)).prod
        (brownianBridgeLaw hT x y W :
          Measure C(Set.Icc (0 : ℝ) (T : ℝ), ℝ)))) ≤
      ENNReal.ofReal
        (Real.sqrt 2 * occupationExponentialBound (T / 2) (2 * α)) ∧
    Integrable (fun X => Real.exp ((α : ℝ) *
      (potentialOccupation V
        (intervalPathOnNonnegTime (X.2 - X.1))).toReal))
      ((brownianBridgeLaw hT x y W :
          Measure C(Set.Icc (0 : ℝ) (T : ℝ), ℝ)).prod
        (brownianBridgeLaw hT x y W :
          Measure C(Set.Icc (0 : ℝ) (T : ℝ), ℝ))) ∧
    (∫ X, Real.exp ((α : ℝ) *
        (potentialOccupation V
          (intervalPathOnNonnegTime (X.2 - X.1))).toReal)
      ∂((brownianBridgeLaw hT x y W :
          Measure C(Set.Icc (0 : ℝ) (T : ℝ), ℝ)).prod
        (brownianBridgeLaw hT x y W :
          Measure C(Set.Icc (0 : ℝ) (T : ℝ), ℝ)))) ≤
      Real.sqrt 2 * occupationExponentialBound (T / 2) (2 * α) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.two_brownianBridge_potentialOccupationExponential_le_provider W hW T hT x y V hV hmass α
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws

end
-- FROZEN_ANCHOR_SUFFIX_END
