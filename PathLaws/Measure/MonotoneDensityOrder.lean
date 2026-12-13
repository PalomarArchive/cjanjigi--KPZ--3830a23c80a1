module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Order.UpperLower.Basic

/-! Increasing-test order from the order-two inequality between probability densities. -/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace PathLaws

private theorem density_set_integral (Q : ProbabilityMeasure ℝ) (p : ℝ → ℝ)
    (hp₀ : ∀ x, 0 ≤ p x) (hp : Integrable p volume)
    (hQ : Q.toMeasure = volume.withDensity (ENNReal.ofReal ∘ p))
    (S : Set ℝ) (hS : MeasurableSet S) :
    (∫ x in S, p x) = Q.toMeasure.real S := by
  rw [hQ, measureReal_def, withDensity_apply _ hS]
  exact integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hp₀)
    hp.integrableOn.aestronglyMeasurable

private theorem density_upper_set_le (Q R : ProbabilityMeasure ℝ) (p q : ℝ → ℝ)
    (hp : Measurable p ∧ (∀ x, 0 ≤ p x) ∧ Integrable p volume)
    (hq : Measurable q ∧ (∀ x, 0 ≤ q x) ∧ Integrable q volume)
    (hQ : Q.toMeasure = volume.withDensity (ENNReal.ofReal ∘ p))
    (hR : R.toMeasure = volume.withDensity (ENNReal.ofReal ∘ q))
    (hcross : ∀ a b, a < b → q a * p b ≤ p a * q b)
    (S : Set ℝ) (hS : MeasurableSet S)
    (hsep : ∀ a ∈ Sᶜ, ∀ b ∈ S, a < b) :
    Q.toMeasure S ≤ R.toMeasure S := by
  -- Integrate the order-two inequality first above the cut, then below it.
  have hinner (a : ℝ) (ha : a ∈ Sᶜ) :
      q a * (∫ b in S, p b) ≤ p a * (∫ b in S, q b) := by
    simp only [← integral_const_mul]
    exact setIntegral_mono_on (hp.2.2.integrableOn.const_mul (q a))
      (hq.2.2.integrableOn.const_mul (p a)) hS
      (fun b hb => hcross a b (hsep a ha b hb))
  have hprod : (∫ a in Sᶜ, q a) * (∫ b in S, p b) ≤
      (∫ a in Sᶜ, p a) * (∫ b in S, q b) := by
    simp only [← integral_mul_const]
    exact setIntegral_mono_on (hq.2.2.integrableOn.mul_const _)
      (hp.2.2.integrableOn.mul_const _) hS.compl hinner
  -- The complementary masses sum to one, so the mixed product cancels.
  have hp₁ : (∫ a in S, p a) + (∫ a in Sᶜ, p a) = 1 := by
    rw [integral_add_compl hS hp.2.2]
    simpa only [Measure.restrict_univ, measureReal_def, measure_univ, ENNReal.toReal_one] using
      density_set_integral Q p hp.2.1 hp.2.2 hQ univ MeasurableSet.univ
  have hq₁ : (∫ a in S, q a) + (∫ a in Sᶜ, q a) = 1 := by
    rw [integral_add_compl hS hq.2.2]
    simpa only [Measure.restrict_univ, measureReal_def, measure_univ, ENNReal.toReal_one] using
      density_set_integral R q hq.2.1 hq.2.2 hR univ MeasurableSet.univ
  have hle : (∫ a in S, p a) ≤ ∫ a in S, q a := by
    have hpcomp : (∫ a in Sᶜ, p a) = 1 - ∫ a in S, p a := by linarith only [hp₁]
    have hqcomp : (∫ a in Sᶜ, q a) = 1 - ∫ a in S, q a := by linarith only [hq₁]
    rw [hpcomp, hqcomp] at hprod
    nlinarith only [hprod]
  rw [density_set_integral Q p hp.2.1 hp.2.2 hQ S hS,
    density_set_integral R q hq.2.1 hq.2.2 hR S hS] at hle
  exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp hle

private theorem upper_set_eq_ray (S : Set ℝ) (hS : IsUpperSet S)
    (hne : S.Nonempty) (hproper : S ≠ univ) :
    ∃ a : ℝ, S = Ici a ∨ S = Ioi a := by
  obtain ⟨b, hb⟩ := (Set.ne_univ_iff_exists_notMem S).mp hproper
  have hbelow : BddBelow S := ⟨b, fun x hx => le_of_not_gt (fun h => hb (hS h.le hx))⟩
  have hunion : (⋃ x ∈ S, Ici x) = S := by
    ext x
    simp only [mem_iUnion, mem_Ici]
    exact ⟨fun ⟨y, hy, hyx⟩ => hS hyx hy, fun hx => ⟨x, hx, le_rfl⟩⟩
  refine ⟨sInf S, ?_⟩
  by_cases ha : sInf S ∈ S
  · exact Or.inl (hunion.symm.trans ((isGLB_csInf hne hbelow).isLeast ha).biUnion_Ici_eq_Ici)
  · exact Or.inr (hunion.symm.trans ((isGLB_csInf hne hbelow).biUnion_Ici_eq_Ioi ha))

/-- The order-two density inequality implies order for bounded increasing Borel tests,
as in the one-point step of `prop:stochmon` (with the D8 test-class supplement). -/
theorem integral_monotone_le_of_density_cross_mul (Q R : ProbabilityMeasure ℝ)
    (p q : ℝ → ℝ)
    (hp : Measurable p ∧ (∀ x, 0 ≤ p x) ∧ Integrable p volume)
    (hq : Measurable q ∧ (∀ x, 0 ≤ q x) ∧ Integrable q volume)
    (hQ : Q.toMeasure = volume.withDensity (ENNReal.ofReal ∘ p))
    (hR : R.toMeasure = volume.withDensity (ENNReal.ofReal ∘ q))
    (hcross : ∀ a b, a < b → q a * p b ≤ p a * q b) :
    ∀ f : ℝ → ℝ, Measurable f → Monotone f → (∃ C : ℝ, ∀ x, |f x| ≤ C) →
      Integrable f Q.toMeasure ∧ Integrable f R.toMeasure ∧
        (∫ x, f x ∂Q.toMeasure) ≤ ∫ x, f x ∂R.toMeasure := by
  -- Obtain the upper-ray inequalities, including both endpoint conventions.
  have hray (a : ℝ) : Q.toMeasure (Ici a) ≤ R.toMeasure (Ici a) ∧
      Q.toMeasure (Ioi a) ≤ R.toMeasure (Ioi a) := by
    constructor
    · exact density_upper_set_le Q R p q hp hq hQ hR hcross _ measurableSet_Ici
        (fun x hx y hy => (lt_of_not_ge hx).trans_le hy)
    · exact density_upper_set_le Q R p q hp hq hQ hR hcross _ measurableSet_Ioi
        (fun x hx y hy => (le_of_not_gt hx).trans_lt hy)
  intro f hf hmono ⟨C, hC⟩
  have hfQ : Integrable f Q.toMeasure :=
    Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ (fun x => hC x))
  have hfR : Integrable f R.toMeasure :=
    Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ (fun x => hC x))
  refine ⟨hfQ, hfR, ?_⟩
  -- Shift the bounded test to be nonnegative; all its level sets are upper rays.
  have hnonneg (x : ℝ) : 0 ≤ f x + C := by
    have := (abs_le.mp (hC x)).1
    linarith only [this]
  have hlevel (t : ℝ) : Q.toMeasure {x | t ≤ f x + C} ≤
      R.toMeasure {x | t ≤ f x + C} := by
    let S := {x | t ≤ f x + C}
    by_cases hne : S.Nonempty
    · by_cases hproper : S = univ
      · change Q.toMeasure S ≤ R.toMeasure S
        rw [hproper, measure_univ, measure_univ]
      · have hupper : IsUpperSet S := by
          intro x y hxy hx
          change t ≤ f x + C at hx
          change t ≤ f y + C
          exact hx.trans (add_le_add (hmono hxy) (le_refl C))
        obtain ⟨a, ha | ha⟩ := upper_set_eq_ray S hupper hne hproper
        · change Q.toMeasure S ≤ R.toMeasure S
          rw [ha]
          exact (hray a).1
        · change Q.toMeasure S ≤ R.toMeasure S
          rw [ha]
          exact (hray a).2
    · have hempty : S = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
      change Q.toMeasure S ≤ R.toMeasure S
      rw [hempty]
      simp only [measure_empty, le_refl]
  -- Layer-cake integrates the level-set inequalities and then removes the shift.
  have hgQ : Integrable (fun x => f x + C) Q.toMeasure := hfQ.add (integrable_const C)
  have hgR : Integrable (fun x => f x + C) R.toMeasure := hfR.add (integrable_const C)
  have hcake : ENNReal.ofReal (∫ x, f x + C ∂Q.toMeasure) ≤
      ENNReal.ofReal (∫ x, f x + C ∂R.toMeasure) := by
    rw [ofReal_integral_eq_lintegral_ofReal hgQ (ae_of_all _ hnonneg),
      ofReal_integral_eq_lintegral_ofReal hgR (ae_of_all _ hnonneg),
      lintegral_eq_lintegral_meas_le _ (ae_of_all _ hnonneg) (hf.add_const C).aemeasurable,
      lintegral_eq_lintegral_meas_le _ (ae_of_all _ hnonneg) (hf.add_const C).aemeasurable]
    exact lintegral_mono (fun t => hlevel t)
  have hreal := (ENNReal.ofReal_le_ofReal_iff
    (integral_nonneg hnonneg)).mp hcake
  rw [integral_add hfQ (integrable_const C), integral_add hfR (integrable_const C)] at hreal
  simpa only [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one,
    one_smul, add_le_add_iff_right] using hreal

end PathLaws
