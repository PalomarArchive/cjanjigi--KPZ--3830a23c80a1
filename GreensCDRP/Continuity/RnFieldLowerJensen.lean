module

public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Tactic

/-! The lower-integral Jensen step of D2, without a measurability assumption. -/

open MeasureTheory
open scoped ENNReal

public section
namespace GreensCDRP

theorem lintegral_rpow_le_rpow_lintegral_rpow :
    ∀ (Ω : Type*) [mΩ : MeasurableSpace Ω] (P : @Measure Ω mΩ) [IsProbabilityMeasure P]
      (f : Ω → ℝ≥0∞) (p q : ℝ), 0 < p → p ≤ q →
      (∫⁻ ω, f ω ^ p ∂P) ≤ (∫⁻ ω, f ω ^ q ∂P) ^ (p / q) := by
  intro Ω mΩ P _ f p q hp hpq
  rcases hpq.eq_or_lt with hpq | hpq
  · subst q
    rw [div_self hp.ne', ENNReal.rpow_one]
  have hq : 0 < q := hp.trans hpq
  obtain ⟨g, hg, hgf, hge⟩ := @exists_measurable_le_lintegral_eq Ω mΩ P (fun ω => f ω ^ p)
  have hr : 1 < q / p := (one_lt_div hp).mpr hpq
  have hholder := Real.HolderConjugate.conjExponent hr
  have hh := ENNReal.lintegral_mul_le_Lp_mul_Lq P hholder hg.aemeasurable
    (g := fun _ => 1) aemeasurable_const
  have hbound : (∫⁻ ω, g ω ∂P) ≤ (∫⁻ ω, g ω ^ (q / p) ∂P) ^ (p / q) := by
    have he : 1 / (q / p) = p / q := by field_simp
    simpa only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_one, measure_univ, he]
      using hh
  rw [hge]
  refine hbound.trans (ENNReal.rpow_le_rpow ?_ (div_nonneg hp.le hq.le))
  refine lintegral_mono fun ω => ?_
  calc
    g ω ^ (q / p) ≤ (f ω ^ p) ^ (q / p) :=
      ENNReal.rpow_le_rpow (hgf ω) (div_nonneg hq.le hp.le)
    _ = f ω ^ q := by rw [← ENNReal.rpow_mul]; congr 1; field_simp

end GreensCDRP
end
