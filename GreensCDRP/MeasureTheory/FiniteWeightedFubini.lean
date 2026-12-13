module

public import GreensCDRP.MeasureTheory.IsometryFubini
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul

/-!
# Stochastic Fubini with a finite weighted outer measure

The printed stochastic Fubini steps in `lem:uniq` and `lem:ChaKol`, with the weighting
specified by amended D4, use a positive integrable weight `w`. The measure `w μ` is finite,
and dividing the family by `w` gives uniformly bounded `L²` norms. Apply stochastic Fubini
to that finite measure, then cancel the weight in both ordinary integrals. In the Gaussian
applications, `w` is a heat kernel, possibly multiplied by the deterministic second-moment
envelope of the random initial density.
-/

@[expose] public section

namespace GreensCDRP

open MeasureTheory
open scoped ENNReal

private theorem weighted_l2_formula {α : Type*} [MeasurableSpace α] (ν : Measure α)
    (f : α → ℝ) (hf : Measurable f) :
    eLpNorm f 2 ν = (∫⁻ q, ‖f q‖ₑ ^ 2 ∂ν) ^ (1 / 2 : ℝ) := by
  simpa only [ENNReal.toReal_ofNat, ENNReal.rpow_two] using
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) hf.aestronglyMeasurable

private theorem integrable_div_weight_iff {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (w : α → ℝ) (hw : Measurable w) (hwpos : ∀ y, 0 < w y)
    (f : α → ℝ) :
    Integrable (fun y => f y / w y) (μ.withDensity (fun y => ENNReal.ofReal (w y))) ↔
      Integrable f μ := by
  rw [integrable_withDensity_iff_integrable_smul' hw.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (le_of_lt (hwpos _)), smul_eq_mul,
    mul_div_cancel₀ _ (ne_of_gt (hwpos _))]

private theorem integral_div_weight {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (w : α → ℝ) (hw : Measurable w) (hwpos : ∀ y, 0 < w y)
    (f : α → ℝ)
    (hf : Integrable (fun y => f y / w y) (μ.withDensity (fun y => ENNReal.ofReal (w y)))) :
    Integrable f μ ∧
      (∫ y, f y / w y ∂μ.withDensity (fun y => ENNReal.ofReal (w y))) = ∫ y, f y ∂μ := by
  refine ⟨(integrable_div_weight_iff μ w hw hwpos f).mp hf, ?_⟩
  rw [integral_withDensity_eq_integral_toReal_smul hw.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (le_of_lt (hwpos _)), smul_eq_mul,
    mul_div_cancel₀ _ (ne_of_gt (hwpos _))]

/-- Stochastic Fubini in the printed proofs of `lem:uniq` and `lem:ChaKol` (amended D4):
if the `L²` norm of `F y` is bounded by `C * w y`, where `w` is positive and has finite
integral, use the finite measure `w μ` and the normalized family `F y / w y`. The resulting
interchange under `μ` includes almost-everywhere integrability of both scalar families. -/
theorem exists_integral_mem_of_isometry_of_weight {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (D : Submodule ℝ (Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ)))))
    (hD : IsClosed (D : Set (Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ))))))
    (J : D →ₗᵢ[ℝ] Lp ℝ 2 P) (μ : Measure ℝ)
    (w : ℝ → ℝ) (hw : Measurable w) (hwpos : ∀ y, 0 < w y)
    (hweight : ∫⁻ y, ENNReal.ofReal (w y) ∂μ < ⊤)
    (F : ℝ → Ω × (ℝ × ℝ) → ℝ) (hF : Measurable (Function.uncurry F))
    (Ψ : ℝ → Ω → ℝ) (hΨ : Measurable (Function.uncurry Ψ))
    (hFD : ∀ᵐ y ∂μ, ∃ X : D,
      ((X : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ)))) : Ω × (ℝ × ℝ) → ℝ)
        =ᵐ[P.prod (volume : Measure (ℝ × ℝ))] F y ∧ (J X : Ω → ℝ) =ᵐ[P] Ψ y)
    (C : ℝ≥0∞) (hC : C < ⊤)
    (hbound : ∀ᵐ y ∂μ,
      (∫⁻ q, ‖F y q‖ₑ ^ 2 ∂(P.prod (volume : Measure (ℝ × ℝ)))) ^ (1 / 2 : ℝ) ≤
        ENNReal.ofReal (w y) * C) :
    (∀ᵐ q ∂(P.prod (volume : Measure (ℝ × ℝ))), Integrable (fun y => F y q) μ) ∧
      (∀ᵐ ω ∂P, Integrable (fun y => Ψ y ω) μ) ∧
      ∃ X : D, ((X : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ)))) : Ω × (ℝ × ℝ) → ℝ)
          =ᵐ[P.prod (volume : Measure (ℝ × ℝ))] (fun q => ∫ y, F y q ∂μ) ∧
        (J X : Ω → ℝ) =ᵐ[P] fun ω => ∫ y, Ψ y ω ∂μ := by
  -- `lem:uniq`, source 1984–2000: take the finite heat-kernel weighted measure (D4).
  let ν := μ.withDensity (fun y => ENNReal.ofReal (w y))
  have : IsFiniteMeasure ν := isFiniteMeasure_withDensity hweight.ne
  let G : ℝ → Ω × (ℝ × ℝ) → ℝ := fun y q => F y q / w y
  let Θ : ℝ → Ω → ℝ := fun y ω => Ψ y ω / w y
  have hG : Measurable (Function.uncurry G) := hF.div (hw.comp measurable_fst)
  have hΘ : Measurable (Function.uncurry Θ) := hΨ.div (hw.comp measurable_fst)
  -- The normalized family remains in the closed domain, and linearity normalizes its image.
  have hGD : ∀ᵐ y ∂ν, ∃ X : D,
      ((X : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ)))) : Ω × (ℝ × ℝ) → ℝ)
        =ᵐ[P.prod (volume : Measure (ℝ × ℝ))] G y ∧ (J X : Ω → ℝ) =ᵐ[P] Θ y := by
    apply (withDensity_absolutelyContinuous μ _).ae_le
    filter_upwards [hFD] with y hy
    obtain ⟨X, hX, hJX⟩ := hy
    refine ⟨(w y)⁻¹ • X, ?_, ?_⟩
    · have hcoe : (((w y)⁻¹ • X : D) : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ)))) =
          (w y)⁻¹ • (X : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ)))) := rfl
      rw [hcoe]
      filter_upwards [Lp.coeFn_smul (w y)⁻¹
        (X : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ)))), hX] with q hq hXq
      rw [hq, Pi.smul_apply, smul_eq_mul, hXq]
      exact (div_eq_inv_mul _ _).symm
    · rw [map_smul]
      filter_upwards [Lp.coeFn_smul (w y)⁻¹ (J X), hJX] with ω hω hJXω
      rw [hω, Pi.smul_apply, smul_eq_mul, hJXω]
      exact (div_eq_inv_mul _ _).symm
  -- The heat-kernel bound becomes a uniform `L²` bound after division by the weight.
  have hnormalized : ∀ᵐ y ∂ν,
      (∫⁻ q, ‖G y q‖ₑ ^ 2 ∂(P.prod (volume : Measure (ℝ × ℝ)))) ^ (1 / 2 : ℝ) ≤ C := by
    apply (withDensity_absolutelyContinuous μ _).ae_le
    filter_upwards [hbound] with y hy
    have hFy : Measurable (F y) := hF.comp (measurable_prodMk_left (x := y))
    have hGy : Measurable (G y) := hG.comp (measurable_prodMk_left (x := y))
    rw [← weighted_l2_formula _ _ hGy]
    have hscale : G y = (w y)⁻¹ • F y := by
      funext q
      exact div_eq_inv_mul _ _
    rw [hscale, eLpNorm_const_smul, enorm_inv (ne_of_gt (hwpos y)),
      Real.enorm_eq_ofReal (le_of_lt (hwpos y)), weighted_l2_formula _ _ hFy]
    calc
      _ ≤ (ENNReal.ofReal (w y))⁻¹ * (ENNReal.ofReal (w y) * C) :=
        mul_le_mul_right hy _
      _ = C := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel
          (ENNReal.ofReal_ne_zero_iff.mpr (hwpos y)) ENNReal.ofReal_ne_top, one_mul]
  -- `lem:uniq`, source 1984; `lem:ChaKol`, source 1137: apply Fubini to finite `ν`.
  have hL1 : ∫⁻ y,
      (∫⁻ q, ‖G y q‖ₑ ^ 2 ∂(P.prod (volume : Measure (ℝ × ℝ)))) ^ (1 / 2 : ℝ) ∂ν < ⊤ := by
    calc
      _ ≤ ∫⁻ _y, C ∂ν := lintegral_mono_ae hnormalized
      _ = C * ν Set.univ := lintegral_const C
      _ < ⊤ := ENNReal.mul_lt_top hC (measure_lt_top ν Set.univ)
  obtain ⟨hGi, hΘi, X, hX, hJX⟩ :=
    exists_integral_mem_of_isometry P D hD J ν G hG Θ hΘ hGD hL1
  -- Cancel the positive weight in the integrability statements and both integrals.
  refine ⟨?_, ?_, X, ?_, ?_⟩
  · filter_upwards [hGi] with q hq
    exact (integrable_div_weight_iff μ w hw hwpos (fun y => F y q)).mp hq
  · filter_upwards [hΘi] with ω hω
    exact (integrable_div_weight_iff μ w hw hwpos (fun y => Ψ y ω)).mp hω
  · filter_upwards [hX, hGi] with q hq hqi
    exact hq.trans (integral_div_weight μ w hw hwpos (fun y => F y q) hqi).2
  · filter_upwards [hJX, hΘi] with ω hω hωi
    exact hω.trans (integral_div_weight μ w hw hwpos (fun y => Ψ y ω) hωi).2

end GreensCDRP

end
