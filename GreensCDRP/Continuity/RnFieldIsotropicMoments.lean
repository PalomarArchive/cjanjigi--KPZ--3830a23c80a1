module

public import GreensCDRP.Frozen.Assumptions.EndpointInverseTemperatureHolderSeminorm
public import GreensCDRP.Frozen.Assumptions.EndpointHolderSeminorm
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Frozen.Assumptions.TimeSpaceBox
public import GreensCDRP.Frozen.Assumptions.WhiteNoise
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

import GreensCDRP.Continuity.RnFieldIsotropicInverseMoments
import GreensCDRP.Continuity.RnFieldIsotropicFixedMoments
import GreensCDRP.Continuity.RnFieldIsotropicFixedInverseMoments
import Mathlib.Tactic

/-! # Same-order CDRP Hölder moments for the growth bounds

The three chart estimates from `prop:rncont` are assembled at the original
order `p`, as required by `cor:growth`. Their constants are chosen before
the probability space and field. -/

@[expose] public section
namespace GreensCDRP
open MeasureTheory
open scoped ENNReal
universe u

open Continuity

/-- One constant controls the joint reciprocal, fixed positive, and fixed
reciprocal Hölder moments at order `p` (`prop:rncont`, `cor:growth`). -/
theorem isRnField_isotropic_moment_le :
    ∀ p σ : ℝ, 70 < p → σ ∈ Set.Ioo 0 (1 / 14 - 5 / p) →
      ∃ C : ℝ, 0 < C ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ), IsWhiteNoise P W →
      ∀ Z : Ω → C(↥timeOrderedQuadruples × ℝ, ℝ), IsNormalizedGreenField P W Z →
      ∀ T K B : ℝ, 1 < T → 1 < K → 1 < B →
        let w : ℝ → ℝ → ℝ≥0∞ := fun a z =>
          if a = 0 then 1 else if a < 0 ∧ z ≤ 0 then ∞ else ENNReal.ofReal |z| ^ a
        let D : ℝ → ℝ → ℝ → ℝ≥0∞ := fun a H b =>
          ⨆ (r : ℝ) (hr : r ∈ Set.Icc 0 H),
            ∫⁻ ω, w a (Z ω (⟨(0, 0, r, 0), hr.1⟩, b)) ∂P
        (∫⁻ ω, (endpointInverseTemperatureHolderSeminorm σ σ σ (timeSpaceBox T K ×ˢ Set.Icc (-B) B)
          (fun q => (Z ω (⟨q.1.1, q.2.1.1⟩, q.1.2))⁻¹)) ^ p ∂P) ≤
          ENNReal.ofReal (C * Real.exp (C * B ^ (2 * p) * T ^ (p / 2)) *
            K ^ (5 * p / 2)) * (D (-8 * p) (2 * T) (2 * B)) ^ (1 / 4 : ℝ) ∧
        ∀ β : ℝ,
          (∫⁻ ω, (endpointHolderSeminorm σ σ (timeSpaceBox T K)
            (fun a => Z ω (⟨a.1, a.2.1⟩, β))) ^ p ∂P) ≤
            ENNReal.ofReal (C * |β| ^ p * (T * K) ^ (5 * p / 2)) * D p (2 * T) β ∧
          (∫⁻ ω, (endpointHolderSeminorm σ σ (timeSpaceBox T K)
            (fun a => (Z ω (⟨a.1, a.2.1⟩, β))⁻¹)) ^ p ∂P) ≤
            ENNReal.ofReal (C * (1 + |β|) ^ p * (T * K) ^ (5 * p / 2)) *
              (D (-8 * p) (2 * T) β) ^ (1 / 4 : ℝ) *
              (D (2 * p) (2 * T) β) ^ (3 / 2 : ℝ) := by
  intro p σ hp hσ
  obtain ⟨C₁, hC₁, h₁⟩ := joint_inv_moment_le.{u} p σ hp hσ
  obtain ⟨C₂, hC₂, h₂⟩ := fixed_moment_le.{u} p σ hp hσ
  obtain ⟨C₃, hC₃, h₃⟩ := fixed_inv_moment_le.{u} p σ hp hσ
  refine ⟨C₁ + C₂ + C₃, by positivity, ?_⟩
  intro Ω _ P _ W hW Z hZ T K B hT hK hB w D
  have hC1 : C₁ ≤ C₁ + C₂ + C₃ := by linarith
  have hC2 : C₂ ≤ C₁ + C₂ + C₃ := by linarith
  have hC3 : C₃ ≤ C₁ + C₂ + C₃ := by linarith
  have hu : 0 ≤ B ^ (2 * p) * T ^ (p / 2) := by positivity
  have hE : Real.exp (C₁ * B ^ (2 * p) * T ^ (p / 2)) ≤
      Real.exp ((C₁ + C₂ + C₃) * B ^ (2 * p) * T ^ (p / 2)) := by
    apply Real.exp_le_exp.mpr
    have := mul_le_mul_of_nonneg_right hC1 hu
    linarith
  refine ⟨(h₁ Ω P W hW Z hZ T K B hT hK hB).trans
    (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl), fun β => ⟨?_, ?_⟩⟩
  · exact mul_le_mul_of_nonneg_right (mul_le_mul hC1 hE (by positivity) (by positivity))
      (by positivity)
  · refine (h₂ Ω P W hW Z hZ T K β hT hK).trans
      (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC2 (by positivity))
      (by positivity)
  · refine (h₃ Ω P W hW Z hZ T K β hT hK).trans
      (mul_le_mul' (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl) le_rfl)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC3 (by positivity))
      (by positivity)

end GreensCDRP
end
