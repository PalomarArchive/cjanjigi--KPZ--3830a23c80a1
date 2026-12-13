module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# F1: Minkowski's integral inequality in `L²`, in `ℝ≥0∞`
-/

public section
namespace GreensCDRP
open MeasureTheory
open scoped ENNReal

private theorem root_sq (x : ℝ≥0∞) : (x ^ (1 / 2 : ℝ)) ^ 2 = x := by
  simpa using ENNReal.rpow_inv_natCast_pow (n := 2) (by decide) x

private theorem sq_root (x : ℝ≥0∞) : (x ^ 2) ^ (1 / 2 : ℝ) = x := by
  simpa using ENNReal.pow_rpow_inv_natCast (n := 2) (by decide) x

/-- F1. Minkowski's integral inequality in `L²(ν)` for `ℝ≥0∞`-valued integrands. -/
theorem rpow_lintegral_sq_lintegral_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) [SFinite μ] (ν : Measure β) [SFinite ν] (F : α → β → ℝ≥0∞)
    (hF : Measurable (Function.uncurry F)) :
    (∫⁻ b, (∫⁻ a, F a b ∂μ) ^ 2 ∂ν) ^ (1 / 2 : ℝ) ≤
      ∫⁻ a, (∫⁻ b, F a b ^ 2 ∂ν) ^ (1 / 2 : ℝ) ∂μ := by
  let w : α → ℝ≥0∞ := fun a => (∫⁻ b, F a b ^ 2 ∂ν) ^ (1 / 2 : ℝ)
  let A := ∫⁻ a, w a ∂μ
  change _ ≤ A
  by_cases hA : A = ⊤
  · simp [hA]
  have hw : Measurable w := (hF.pow_const 2).lintegral_prod_right'.pow_const _
  have hws (a : α) : w a ^ 2 = ∫⁻ b, F a b ^ 2 ∂ν := root_sq _
  have hzero : ∀ᵐ a ∂μ, ∀ᵐ b ∂ν, w a ≠ 0 ∨ F a b = 0 := by
    apply Filter.Eventually.of_forall
    intro a
    by_cases ha : w a = 0
    · have hz : ∫⁻ b, F a b ^ 2 ∂ν = 0 := by rw [← hws a, ha]; simp
      have he := (lintegral_eq_zero_iff ((hF.comp (f := fun b => (a,b))
        measurable_prodMk_left).pow_const 2)).mp hz
      filter_upwards [he] with b hb
      exact Or.inr (eq_zero_of_pow_eq_zero hb)
    · exact Filter.Eventually.of_forall fun _ => Or.inl ha
  have hzero' : ∀ᵐ b ∂ν, ∀ᵐ a ∂μ, w a ≠ 0 ∨ F a b = 0 := by
    apply (Measure.ae_ae_comm _).mp hzero
    exact (measurableSet_eq_fun (hw.comp measurable_fst) measurable_const).compl.union
      (measurableSet_eq_fun hF measurable_const)
  let H : α → β → ℝ≥0∞ := fun a b => F a b ^ 2 / w a
  have hH : Measurable (Function.uncurry H) :=
    (hF.pow_const 2).div (hw.comp measurable_fst)
  have hbound : ∀ᵐ b ∂ν, (∫⁻ a, F a b ∂μ) ^ 2 ≤ A * ∫⁻ a, H a b ∂μ := by
    filter_upwards [hzero'] with b hb
    have heq : (fun a => w a ^ (1 / 2 : ℝ) * H a b ^ (1 / 2 : ℝ)) =ᵐ[μ]
        (fun a => F a b) := by
      filter_upwards [hb, ae_lt_top hw hA] with a ha hat
      rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      change (w a * (F a b ^ 2 / w a)) ^ (1 / 2 : ℝ) = F a b
      by_cases hw0 : w a = 0
      · have hf0 := ha.resolve_left (not_not.mpr hw0)
        simp [hw0, hf0]
      · rw [ENNReal.mul_div_cancel hw0 hat.ne, sq_root]
    have hc := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
      (hw.pow_const (1 / 2 : ℝ)).aemeasurable
      ((hH.comp (f := fun a => (a,b)) measurable_prodMk_right).pow_const
        (1 / 2 : ℝ)).aemeasurable
    simp only [Pi.mul_apply, Function.comp_apply, Function.uncurry_apply_pair] at hc
    rw [lintegral_congr_ae heq] at hc
    simp only [ENNReal.rpow_two, root_sq] at hc
    have hc2 := pow_le_pow_left₀ zero_le hc 2
    simpa only [mul_pow, root_sq] using hc2
  have hnorm : ∫⁻ b, ∫⁻ a, H a b ∂μ ∂ν ≤ A := by
    rw [← lintegral_lintegral_swap hH.aemeasurable]
    apply lintegral_mono
    intro a
    change (∫⁻ b, F a b ^ 2 * (w a)⁻¹ ∂ν) ≤ w a
    have hFa : Measurable (fun b => F a b ^ 2) :=
      (hF.comp (f := fun b => (a,b)) measurable_prodMk_left).pow_const 2
    rw [lintegral_mul_const _ hFa, ← hws a]
    calc
      w a ^ 2 * (w a)⁻¹ = w a * (w a * (w a)⁻¹) := by rw [pow_two, mul_assoc]
      _ ≤ w a * 1 := mul_le_mul_right (ENNReal.mul_inv_le_one _) _
      _ = w a := mul_one _
  have hs : ∫⁻ b, (∫⁻ a, F a b ∂μ) ^ 2 ∂ν ≤ A ^ 2 := by
    calc
      _ ≤ ∫⁻ b, A * (∫⁻ a, H a b ∂μ) ∂ν := lintegral_mono_ae hbound
      _ = A * ∫⁻ b, ∫⁻ a, H a b ∂μ ∂ν :=
        lintegral_const_mul _ hH.lintegral_prod_left'
      _ ≤ A * A := mul_le_mul_right hnorm _
      _ = A ^ 2 := (pow_two _).symm
  exact (ENNReal.rpow_le_rpow hs (by norm_num)).trans_eq (sq_root A)

end GreensCDRP
end
