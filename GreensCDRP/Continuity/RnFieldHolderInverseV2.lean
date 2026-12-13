module

public import GreensCDRP.Frozen.Assumptions.EndpointInverseTemperatureHolderSeminorm
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Frozen.Assumptions.TimeSpaceBox
public import GreensCDRP.Frozen.Assumptions.WhiteNoise
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import GreensCDRP.Continuity.RnFieldHolderInverse
import GreensCDRP.Continuity.RnFieldHolderInverseV2Aux
import GreensCDRP.Continuity.RnFieldHolderInverseV2Moments
import GreensCDRP.Chaos.Moment.NegativeExponential
import Mathlib.Tactic

/-! # The printed reciprocal Hölder bound

`prop:rncont`(iii), with the author-approved amendment E13/D2. The existing
reciprocal Hölder and Kolmogorov–Chentsov proof is used at a fixed internal
order. Early concatenation, negative-moment submultiplicativity and scaling
bound its internal moment factor exponentially. The time-zero value restores
the printed factor at the printed horizon without changing the constant's
parameter dependence.
-/

@[expose] public section

namespace GreensCDRP.Continuity

open MeasureTheory ProbabilityTheory
open scoped ENNReal

universe u

/-- The printed reciprocal Hölder bound of `prop:rncont`(iii), with the moment
factor restored according to amended E13/D2. The constant depends only on
`p, α, γ, η, θ₁, θ₂`. -/
theorem rnField_inv_holder_moment_le :
    ∀ p α γ η θ₁ θ₂ : ℝ, 70 < p → α ∈ Set.Ioo 0 (1 / 14 - 5 / p) →
      γ ∈ Set.Ioo 0 (1 / 2 - 5 / p) → η ∈ Set.Ioo 0 (1 - 5 / p) →
      θ₁ ∈ Set.Ioo 0 1 → θ₂ ∈ Set.Ioo 0 1 → θ₁ + 2 * θ₂ = 1 →
      ∃ C : ℝ, 0 < C ∧
        ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ), IsWhiteNoise P W →
        ∀ Z : Ω → C(↥timeOrderedQuadruples × ℝ, ℝ), IsNormalizedGreenField P W Z →
        ∀ T K B : ℝ, 1 ≤ T → 1 ≤ K → 1 ≤ B →
          let a := -2 * p / θ₂
          let w : ℝ → ℝ≥0∞ := fun z =>
            if a = 0 then 1 else if a < 0 ∧ z ≤ 0 then ∞ else ENNReal.ofReal |z| ^ a
          let D : ℝ≥0∞ := ⨆ (r : ℝ) (hr : r ∈ Set.Icc 0 T),
            ∫⁻ ω, w (Z ω (⟨(0, 0, r, 0), hr.1⟩, B)) ∂P
          (∫⁻ ω, (endpointInverseTemperatureHolderSeminorm α γ η (timeSpaceBox T K ×ˢ Set.Icc (-B) B)
            (fun u => (Z ω (⟨u.1.1, u.2.1.1⟩, u.1.2))⁻¹)) ^ p ∂P) ≤
            ENNReal.ofReal (C * Real.exp
              (C * B ^ (p / θ₁) * T ^ (p / (4 * θ₁))) * K ^ p) *
                D ^ (2 * θ₂) := by
  intro p α γ η θ₁ θ₂ hp hα hγ hη hθ₁ hθ₂ hθ
  have hp0 : 0 < p := lt_trans (by norm_num : (0 : ℝ) < 70) hp
  have hθ₂0 : 0 < θ₂ := hθ₂.1
  -- Fix the higher order required by the corrected anisotropic continuity theorem.
  let q := 7 * p
  let r := 2 * θ₂ * p / q
  have hq : (33 / 5 : ℝ) * p ≤ q := by dsimp only [q]; linarith only [hp0]
  have hq0 : 0 < q := mul_pos (by norm_num) hp0
  have hr : 0 ≤ r := div_nonneg (mul_nonneg (by positivity) hp0.le) hq0.le
  obtain ⟨C₀, hC₀, hholder⟩ := isRnField_inv_holder_moment_le.{u}
    p α γ η θ₁ θ₂ hp hα hγ hη hθ₁ hθ₂ hθ q hq
  -- Early concatenation and submultiplicativity give the scaled exponential
  -- bound at the fixed internal negative order, before choosing the field or box.
  obtain ⟨Cₙ, hCₙ, hnegative⟩ :=
    isRnField_negative_envelope_exponential (2 * q / θ₂) (by positivity)
  let C := C₀ * Cₙ ^ r + C₀ + r * Cₙ + 1
  refine ⟨C, by dsimp only [C]; positivity, ?_⟩
  intro Ω _ P _ W hW Z hZ T K B hT hK hB a w D
  let Dᵢ : ℝ≥0∞ := ⨆ (t : ℝ) (ht : t ∈ Set.Icc 0 (2 * T)),
    ∫⁻ ω, (if -2 * q / θ₂ = 0 then 1 else
      if -2 * q / θ₂ < 0 ∧ Z ω (⟨(0, 0, t, 0), ht.1⟩, B) ≤ 0 then ∞
      else ENNReal.ofReal |Z ω (⟨(0, 0, t, 0), ht.1⟩, B)| ^ (-2 * q / θ₂)) ∂P
  have hT0 : 0 ≤ T := zero_le_one.trans hT
  have hDᵢ : Dᵢ ≤ ENNReal.ofReal (Cₙ * Real.exp (Cₙ * T * B ^ 4)) := by
    have he := (hnegative Ω P W hW Z hZ T B hT0).2
    simpa only [Dᵢ, neg_div, neg_mul] using he
  -- Reuse the printed reciprocal increment, chart and Hölder/KC argument.
  have hbound := hholder Ω P W hW Z hZ T K B hT hK hB
  change (∫⁻ ω, (endpointInverseTemperatureHolderSeminorm α γ η (timeSpaceBox T K ×ˢ Set.Icc (-B) B)
    (fun u => (Z ω (⟨u.1.1, u.2.1.1⟩, u.1.2))⁻¹)) ^ p ∂P) ≤
      ENNReal.ofReal (C₀ * Real.exp
        (C₀ * B ^ (p / θ₁) * T ^ (p / (4 * θ₁))) * K ^ p) * Dᵢ ^ r at hbound
  -- Absorb all internal negative moments in the printed exponential.
  have habsorb :
      ENNReal.ofReal (C₀ * Real.exp
        (C₀ * B ^ (p / θ₁) * T ^ (p / (4 * θ₁))) * K ^ p) * Dᵢ ^ r ≤
      ENNReal.ofReal (C * Real.exp
        (C * B ^ (p / θ₁) * T ^ (p / (4 * θ₁))) * K ^ p) := by
    calc
      _ ≤ ENNReal.ofReal (C₀ * Real.exp
          (C₀ * B ^ (p / θ₁) * T ^ (p / (4 * θ₁))) * K ^ p) *
          ENNReal.ofReal (Cₙ * Real.exp (Cₙ * T * B ^ 4)) ^ r :=
        mul_le_mul' le_rfl (ENNReal.rpow_le_rpow hDᵢ hr)
      _ = ENNReal.ofReal ((C₀ * Real.exp
          (C₀ * B ^ (p / θ₁) * T ^ (p / (4 * θ₁))) * K ^ p) *
          (Cₙ * Real.exp (Cₙ * T * B ^ 4)) ^ r) := by
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hr,
          ← ENNReal.ofReal_mul (by positivity)]
      _ ≤ _ := ENNReal.ofReal_le_ofReal
        (inverse_holder_exponential_absorption (by linarith only [hp])
          hθ₁ hC₀ hCₙ hr hT hK hB)
  -- The printed horizon contains time zero, so its displayed factor is at least one.
  have hD : 1 ≤ D := isRnField_moment_envelope_one_le hZ a T B hT0
  have hDpow : 1 ≤ D ^ (2 * θ₂) := ENNReal.one_le_rpow hD (by positivity)
  exact (hbound.trans habsorb).trans (le_mul_of_one_le_right bot_le hDpow)

end GreensCDRP.Continuity

end
