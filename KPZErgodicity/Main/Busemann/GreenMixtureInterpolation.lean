module

public import KPZErgodicity.Main.Busemann.GreenInterpolation
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Deterministic positive-mixture interpolation for CDRP Green ratios. -/

@[expose] public section

open MeasureTheory

namespace KPZErgodicity

private theorem integrate_interpolation (μ : Measure ℝ) (f₁ f₂ f₃ : ℝ → ℝ) (c d : ℝ)
    (h₁ : Integrable f₁ μ) (h₂ : Integrable f₂ μ) (h₃ : Integrable f₃ μ)
    (hnonneg : ∀ᵐ u ∂μ, 0 ≤ f₂ u - f₁ u)
    (hcompare : ∀ᵐ u ∂μ, (f₂ u - f₁ u) * c ≤ d * (f₃ u - f₂ u)) :
    0 ≤ (∫ u, f₂ u ∂μ) - (∫ u, f₁ u ∂μ) ∧
      ((∫ u, f₂ u ∂μ) - (∫ u, f₁ u ∂μ)) * c ≤
        d * ((∫ u, f₃ u ∂μ) - (∫ u, f₂ u ∂μ)) := by
  -- Integrate the nonnegative increment and the pointwise comparison.
  have hi₁ := h₂.sub h₁
  have hi₂ := h₃.sub h₂
  have hp := integral_nonneg_of_ae hnonneg
  have hc := integral_mono_ae (hi₁.mul_const c) (hi₂.const_mul d) hcompare
  rw [integral_sub h₂ h₁] at hp
  rw [integral_mul_const, integral_const_mul, integral_sub' h₂ h₁,
    integral_sub' h₃ h₂] at hc
  exact ⟨hp, hc⟩

/-- The deterministic positive-mixture step gives right interpolation for CDRP Green ratios
(`cor:what->w`, `bus-shear`). -/
theorem green_ratio_mixture_interpolation_right
    (g : GreensCDRP.NormalizedGreenFunction)
    (hg : GreensCDRP.HasStrictlyTotallyPositiveGreenFunction g)
    (s t : ℝ) (hst : s < t)
    (μ : MeasureTheory.Measure ℝ) (w : ℝ → ℝ) (y z b : ℝ)
    (hw : ∀ᵐ u ∂μ, 0 ≤ w u) (hside : ∀ᵐ u ∂μ, 0 ≤ u)
    (hyz : y < z) (hzb : z < b) :
    let F := fun u x => AppendixC.green g s u t x hst /
      AppendixC.green g s 0 t x hst
    ∀ (_hint_y : MeasureTheory.Integrable (fun u => w u * F u y) μ)
      (_hint_z : MeasureTheory.Integrable (fun u => w u * F u z) μ)
      (_hint_b : MeasureTheory.Integrable (fun u => w u * F u b) μ),
    let P := fun x => ∫ u, w u * F u x ∂μ
    0 ≤ P z - P y ∧
      (P z - P y) * (F (-1) z - F (-1) b) ≤
        (F (-1) y - F (-1) z) * (P b - P z) := by
  intro F hint_y hint_z hint_b
  dsimp only
  apply integrate_interpolation μ _ _ _ _ _ hint_y hint_z hint_b
  · filter_upwards [hw, hside] with u hwu hu
    have hp := (green_ratio_interpolation_right g hg s t hst u y z b hu hyz hzb).1
    have := mul_nonneg hwu hp
    dsimp only at this ⊢
    nlinarith only [this]
  · filter_upwards [hw, hside] with u hwu hu
    have hp := (green_ratio_interpolation_right g hg s t hst u y z b hu hyz hzb).2
    have := mul_le_mul_of_nonneg_left hp hwu
    dsimp only at this ⊢
    nlinarith only [this]

/-- The deterministic positive-mixture step gives left interpolation for CDRP Green ratios
(`cor:what->w`, `bus-shear`). -/
theorem green_ratio_mixture_interpolation_left
    (g : GreensCDRP.NormalizedGreenFunction)
    (hg : GreensCDRP.HasStrictlyTotallyPositiveGreenFunction g)
    (s t : ℝ) (hst : s < t)
    (μ : MeasureTheory.Measure ℝ) (w : ℝ → ℝ) (a y z : ℝ)
    (hw : ∀ᵐ u ∂μ, 0 ≤ w u) (hside : ∀ᵐ u ∂μ, u ≤ 0)
    (hay : a < y) (hyz : y < z) :
    let F := fun u x => AppendixC.green g s u t x hst /
      AppendixC.green g s 0 t x hst
    ∀ (_hint_a : MeasureTheory.Integrable (fun u => w u * F u a) μ)
      (_hint_y : MeasureTheory.Integrable (fun u => w u * F u y) μ)
      (_hint_z : MeasureTheory.Integrable (fun u => w u * F u z) μ),
    let P := fun x => ∫ u, w u * F u x ∂μ
    0 ≤ P y - P z ∧
      (P y - P z) * (F 1 y - F 1 a) ≤
        (F 1 z - F 1 y) * (P a - P y) := by
  intro F hint_a hint_y hint_z
  dsimp only
  apply integrate_interpolation μ _ _ _ _ _ hint_z hint_y hint_a
  · filter_upwards [hw, hside] with u hwu hu
    have hp := (green_ratio_interpolation_left g hg s t hst u a y z hu hay hyz).1
    have := mul_nonneg hwu hp
    dsimp only at this ⊢
    nlinarith only [this]
  · filter_upwards [hw, hside] with u hwu hu
    have hp := (green_ratio_interpolation_left g hg s t hst u a y z hu hay hyz).2
    have := mul_le_mul_of_nonneg_left hp hwu
    dsimp only at this ⊢
    nlinarith only [this]

end KPZErgodicity

end
