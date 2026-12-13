module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Tactic

/-!
# Run 087 intake: pos_I1

Three-factor Hölder bounds inverse increment moments by ordinary increments and negative moments.

Origin: Run 085 (drafting), audited in Run 087 (group IPb)
-/

open MeasureTheory
open scoped ENNReal

public section

namespace GreensCDRP

universe u

/-- Three-factor Hölder for inverse increments, on any measure and with finiteness explicit. -/
theorem inverse_increment_moment_le :
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) (X Y : Ω → ℝ)
      (p θ₁ θ₂ : ℝ),
    Measurable X → Measurable Y → 0 < p →
    θ₁ ∈ Set.Ioo 0 1 → θ₂ ∈ Set.Ioo 0 1 → θ₁ + 2 * θ₂ = 1 →
    (∀ᵐ ω ∂P, 0 < X ω ∧ 0 < Y ω) →
    let A := ∫⁻ ω, ENNReal.ofReal |X ω - Y ω| ^ (p / θ₁) ∂P
    let U := ∫⁻ ω, ENNReal.ofReal (X ω) ^ (-p / θ₂) ∂P
    let V := ∫⁻ ω, ENNReal.ofReal (Y ω) ^ (-p / θ₂) ∂P
    A < ∞ → U < ∞ → V < ∞ →
    let C := A ^ θ₁ * U ^ θ₂ * V ^ θ₂
    (∫⁻ ω, ENNReal.ofReal |(X ω)⁻¹ - (Y ω)⁻¹| ^ p ∂P) ≤ C ∧
      C < ∞ ∧ Integrable (fun ω => |(X ω)⁻¹ - (Y ω)⁻¹| ^ p) P ∧
      (∫ ω, |(X ω)⁻¹ - (Y ω)⁻¹| ^ p ∂P) ≤ C.toReal := by
  intro Ω _ P X Y p θ₁ θ₂ hX hY hp hθ₁ hθ₂ hθ hpos A U V hA hU hV C
  -- the scalar identity on the positive event
  have key : ∀ᵐ ω ∂P, ENNReal.ofReal |(X ω)⁻¹ - (Y ω)⁻¹| ^ p =
      (ENNReal.ofReal |X ω - Y ω| ^ (p / θ₁)) ^ θ₁ *
        (ENNReal.ofReal (X ω) ^ (-p / θ₂)) ^ θ₂ *
          (ENNReal.ofReal (Y ω) ^ (-p / θ₂)) ^ θ₂ := by
    filter_upwards [hpos] with ω hω
    obtain ⟨hx, hy⟩ := hω
    have e1 : p / θ₁ * θ₁ = p := by field_simp [hθ₁.1.ne']
    have e2 : -p / θ₂ * θ₂ = -p := by field_simp [hθ₂.1.ne']
    rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, e1, e2]
    have habs : |(X ω)⁻¹ - (Y ω)⁻¹| = |X ω - Y ω| * (X ω)⁻¹ * (Y ω)⁻¹ := by
      rw [inv_sub_inv hx.ne' hy.ne', abs_div, abs_sub_comm, abs_of_pos (mul_pos hx hy),
        div_eq_mul_inv, mul_inv, mul_assoc]
    rw [habs, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (abs_nonneg _),
      ENNReal.mul_rpow_of_nonneg _ _ hp.le, ENNReal.mul_rpow_of_nonneg _ _ hp.le,
      ENNReal.ofReal_inv_of_pos hx, ENNReal.ofReal_inv_of_pos hy, ENNReal.inv_rpow,
      ENNReal.inv_rpow, ENNReal.rpow_neg, ENNReal.rpow_neg]
  -- three-factor Hölder
  have hmeasA : Measurable fun ω => ENNReal.ofReal |X ω - Y ω| ^ (p / θ₁) :=
    (ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp (hX.sub hY))).pow_const _
  have hmeasU : Measurable fun ω => ENNReal.ofReal (X ω) ^ (-p / θ₂) :=
    (ENNReal.measurable_ofReal.comp hX).pow_const _
  have hmeasV : Measurable fun ω => ENNReal.ofReal (Y ω) ^ (-p / θ₂) :=
    (ENNReal.measurable_ofReal.comp hY).pow_const _
  have hH := ENNReal.lintegral_prod_norm_pow_le (μ := P) (Finset.univ : Finset (Fin 3))
    (f := ![fun ω => ENNReal.ofReal |X ω - Y ω| ^ (p / θ₁),
      fun ω => ENNReal.ofReal (X ω) ^ (-p / θ₂), fun ω => ENNReal.ofReal (Y ω) ^ (-p / θ₂)])
    (p := ![θ₁, θ₂, θ₂])
    (by
      intro i _
      fin_cases i
      · exact hmeasA.aemeasurable
      · exact hmeasU.aemeasurable
      · exact hmeasV.aemeasurable)
    (by simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; linarith)
    (by
      intro i _
      fin_cases i
      · exact hθ₁.1.le
      · exact hθ₂.1.le
      · exact hθ₂.1.le)
  simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at hH
  have hbound : (∫⁻ ω, ENNReal.ofReal |(X ω)⁻¹ - (Y ω)⁻¹| ^ p ∂P) ≤ C := by
    rw [lintegral_congr_ae key]
    exact hH
  have hC : C < ∞ :=
    ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hθ₁.1.le hA.ne)
      (ENNReal.rpow_lt_top_of_nonneg hθ₂.1.le hU.ne))
      (ENNReal.rpow_lt_top_of_nonneg hθ₂.1.le hV.ne)
  have hmeasF : Measurable fun ω => |(X ω)⁻¹ - (Y ω)⁻¹| ^ p :=
    (continuous_abs.measurable.comp (hX.inv.sub hY.inv)).pow_const _
  have hnn : 0 ≤ᵐ[P] fun ω => |(X ω)⁻¹ - (Y ω)⁻¹| ^ p :=
    Filter.Eventually.of_forall fun ω => Real.rpow_nonneg (abs_nonneg _) _
  have hlin : (∫⁻ ω, ENNReal.ofReal (|(X ω)⁻¹ - (Y ω)⁻¹| ^ p) ∂P) =
      ∫⁻ ω, ENNReal.ofReal |(X ω)⁻¹ - (Y ω)⁻¹| ^ p ∂P := by
    refine lintegral_congr fun ω => ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le]
  refine ⟨hbound, hC, ⟨hmeasF.aestronglyMeasurable, ?_⟩, ?_⟩
  · rw [hasFiniteIntegral_iff_ofReal hnn, hlin]
    exact hbound.trans_lt hC
  · rw [integral_eq_lintegral_of_nonneg_ae hnn hmeasF.aestronglyMeasurable, hlin]
    exact ENNReal.toReal_mono hC.ne hbound

end GreensCDRP

end
