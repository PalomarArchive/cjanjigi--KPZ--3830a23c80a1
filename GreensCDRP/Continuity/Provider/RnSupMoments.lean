module

public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Frozen.Assumptions.TimeSpaceBox
public import GreensCDRP.Frozen.Assumptions.WhiteNoise
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

import GreensCDRP.Continuity.RnSupMoments

/-!
# Supremum moments of the normalized field

Box suprema of positive and negative powers of the field satisfy the moment bounds supporting
`cor:growth`.
-/


public section
namespace GreensCDRP.Provider
open MeasureTheory Filter
open scoped ENNReal Topology
universe u

/-- Box suprema of positive and negative powers of the field satisfy the moment bounds supporting
`cor:growth`. Source: `cor:growth`. -/
theorem normalizedGreenField_sup_and_reciprocal_sup_moments_le :
    ∃ p₀ : ℝ, 0 < p₀ ∧ ∀ p : ℝ, p₀ ≤ p → ∃ C : ℝ, 0 < C ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ), IsWhiteNoise P W →
      ∀ Z : Ω → C(↥timeOrderedQuadruples × ℝ, ℝ), IsNormalizedGreenField P W Z →
      ∀ T K B : ℝ, 1 < T → 1 < K → 1 < B →
        let w : ℝ → ℝ → ℝ≥0∞ := fun a z =>
          if a = 0 then 1 else if a < 0 ∧ z ≤ 0 then ∞ else ENNReal.ofReal |z| ^ a
        let D : ℝ → ℝ → ℝ → ℝ≥0∞ := fun a H b =>
          ⨆ (r : ℝ) (hr : r ∈ Set.Icc 0 H),
            ∫⁻ ω, w a (Z ω (⟨(0, 0, r, 0), hr.1⟩, b)) ∂P
        let S : ℝ → Ω → ℝ≥0∞ := fun a ω =>
          ⨆ q : ↥(timeSpaceBox T K ×ˢ Set.Icc (-B) B),
            w a (Z ω (⟨q.1.1, q.2.1.1⟩, q.1.2))
        let F : ℝ → ℝ → Ω → ℝ≥0∞ := fun a b ω =>
          ⨆ q : ↥(timeSpaceBox T K), w a (Z ω (⟨q.1, q.2.1⟩, b))
        (∫⁻ ω, S p ω ∂P) ≤
          ENNReal.ofReal (C * Real.exp (C * B ^ p * T ^ (p / 4)) * K ^ (3 * p)) ∧
        (∫⁻ ω, S (-p) ω ∂P) ≤
          ENNReal.ofReal (C * Real.exp (C * B ^ (2 * p) * T ^ (p / 2)) *
            K ^ (3 * p)) * (D (-8 * p) (2 * T) (2 * B)) ^ (1 / 4 : ℝ) ∧
        ∀ β : ℝ,
          (∫⁻ ω, F p β ω ∂P) ≤
            ENNReal.ofReal (C * (1 + |β|) ^ p * (T * K) ^ (3 * p)) * D p (2 * T) β ∧
          (∫⁻ ω, F (-p) β ω ∂P) ≤
            ENNReal.ofReal (C * (1 + |β|) ^ p * (T * K) ^ (3 * p)) *
              (D (-8 * p) (2 * T) β) ^ (1 / 4 : ℝ) *
              (D (2 * p) (2 * T) β) ^ (3 / 2 : ℝ) :=
  by exact GreensCDRP.isRnField_sup_moment_le

end GreensCDRP.Provider
end
