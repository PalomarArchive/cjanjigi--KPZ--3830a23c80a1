module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Group.Integral

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace KPZErgodicity

/-- The one-dimensional Gaussian prefactor in the Green shape estimate, aux0001, is finite. -/
theorem green_exterior_gaussian_prefactor_lt_top (c : ℝ) (hc : 0 < c) :
    (∫⁻ z : ℝ, ENNReal.ofReal (Real.exp (-(c / 2) * z ^ 2)) ∂volume) < ∞ := by
  -- Gaussian integrability controls the nonnegative integral.
  have h := (integrable_exp_neg_mul_sq (show 0 < c / 2 by positivity)).hasFiniteIntegral
  exact (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun z => (Real.exp_pos _).le)).mp h

/-- The exterior Gaussian cutoff in the Green shape estimate, aux0001, with repair KE38. -/
theorem green_exterior_gaussian_cutoff (c R d x₀ y₀ : ℝ)
    (hc : 0 < c) (hR : 0 ≤ R) (hd : 0 ≤ d)
    (hx : |x₀| ≤ d) (hy : |y₀| ≤ d) :
    (∫⁻ p in (Icc (-(R + d)) (R + d) ×ˢ Icc (-(R + d)) (R + d))ᶜ,
      ENNReal.ofReal (Real.exp (-c * ((p.1 - x₀)^2 + (p.2 - y₀)^2)))
      ∂(volume.prod volume)) ≤
    ENNReal.ofReal (Real.exp (-(c / 2) * R^2)) *
      (∫⁻ z : ℝ, ENNReal.ofReal (Real.exp (-(c / 2) * z^2)) ∂volume)^2 := by
  let f : ℝ → ℝ≥0∞ := fun z => ENNReal.ofReal (Real.exp (-(c / 2) * z^2))
  have hf : Measurable f := by dsimp [f]; fun_prop
  have hshift (a : ℝ) : (∫⁻ z, f (z - a) ∂volume) = ∫⁻ z, f z ∂volume := by
    simpa only [sub_eq_add_neg] using (measurePreserving_add_right volume (-a)).lintegral_comp hf
  have hgeom (u a : ℝ) (ha : |a| ≤ d) (hu : u ∉ Icc (-(R+d)) (R+d)) :
      R^2 ≤ (u-a)^2 := by
    have htri : |u| ≤ |u-a| + |a| := by
      simpa only [sub_add_cancel] using abs_add_le (u-a) a
    have huabs : R+d ≤ |u| := by
      simp only [mem_Icc, not_and_or, not_le] at hu
      rcases hu with h | h
      · rw [abs_of_neg (by linarith)]
        linarith
      · rw [abs_of_pos (by linarith)]
        linarith
    have : R ≤ |u-a| := by linarith
    nlinarith [sq_abs (u-a), abs_nonneg (u-a)]
  -- Outside the square one centered coordinate supplies the cutoff exponent.
  have hpoint (p : ℝ × ℝ) (hp : p ∈ (Icc (-(R+d)) (R+d) ×ˢ Icc (-(R+d)) (R+d))ᶜ) :
      R^2 ≤ (p.1-x₀)^2 + (p.2-y₀)^2 := by
    simp only [mem_compl_iff, mem_prod, not_and_or] at hp
    rcases hp with hp | hp
    · nlinarith [hgeom p.1 x₀ hx hp, sq_nonneg (p.2-y₀)]
    · nlinarith [hgeom p.2 y₀ hy hp, sq_nonneg (p.1-x₀)]
  have hbound (p : ℝ × ℝ) (hp : p ∈ (Icc (-(R+d)) (R+d) ×ˢ Icc (-(R+d)) (R+d))ᶜ) :
      ENNReal.ofReal (Real.exp (-c * ((p.1-x₀)^2 + (p.2-y₀)^2))) ≤
      ENNReal.ofReal (Real.exp (-(c/2)*R^2)) * (f (p.1-x₀) * f (p.2-y₀)) := by
    dsimp [f]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
      ← Real.exp_add, ← Real.exp_add]
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    nlinarith [hpoint p hp]
  -- Integrate the pointwise bound, extend to the plane, and use Tonelli and translation.
  calc
    _ ≤ ∫⁻ p in (Icc (-(R+d)) (R+d) ×ˢ Icc (-(R+d)) (R+d))ᶜ,
        ENNReal.ofReal (Real.exp (-(c/2)*R^2)) * (f (p.1-x₀) * f (p.2-y₀)) ∂(volume.prod volume) :=
      lintegral_mono_ae (ae_restrict_mem (by measurability) |>.mono hbound)
    _ ≤ ∫⁻ p, ENNReal.ofReal (Real.exp (-(c/2)*R^2)) * (f (p.1-x₀) * f (p.2-y₀)) ∂(volume.prod volume) :=
      lintegral_mono' Measure.restrict_le_self le_rfl
    _ = _ := by
      rw [lintegral_const_mul _ (by fun_prop)]
      have hprod := lintegral_prod_mul (μ := volume) (ν := volume)
        (f := fun z : ℝ => f (z-x₀)) (g := fun z : ℝ => f (z-y₀))
        (by fun_prop) (by fun_prop)
      rw [hprod, hshift, hshift]
      simp only [f, pow_two]

end KPZErgodicity
