module

public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.MeasureTheory.Function.AEEqOfLIntegral

/-! # Fourier uniqueness for integrable signed densities

The positive and negative densities define finite measures even when the reference
measure is infinite. Characteristic-function uniqueness identifies them. This
helper supports the Hermite completeness argument in `sec:WNsetting`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal

namespace HermiteSobolev

/-- An integrable real density with vanishing Fourier integrals is zero almost
everywhere; used for Hermite completeness in `sec:WNsetting`. -/
theorem ae_eq_zero_of_fourier_integrals_eq_zero
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E]
    (ρ : Measure E) (h : E → ℝ) (hh : Integrable h ρ)
    (hfourier : ∀ u : E,
      Integrable
        (fun x => Complex.exp (Complex.I * (inner ℝ u x : ℂ)) * (h x : ℂ)) ρ ∧
      (∫ x, Complex.exp (Complex.I * (inner ℝ u x : ℂ)) *
        (h x : ℂ) ∂ρ) = 0) :
    h =ᵐ[ρ] 0 := by
  let p : E → ℝ := fun x => max (h x) 0
  let n : E → ℝ := fun x => max (-h x) 0
  have hp : Integrable p ρ := hh.pos_part
  have hn : Integrable n ρ := hh.neg_part
  have hp0 : ∀ x, 0 ≤ p x := fun x => le_max_right _ _
  have hn0 : ∀ x, 0 ≤ n x := fun x => le_max_right _ _
  have hpf : (∫⁻ x, ENNReal.ofReal (p x) ∂ρ) ≠ ∞ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hp (ae_of_all _ hp0)]
    exact ENNReal.ofReal_ne_top
  have hnf : (∫⁻ x, ENNReal.ofReal (n x) ∂ρ) ≠ ∞ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hn (ae_of_all _ hn0)]
    exact ENNReal.ofReal_ne_top
  -- The positive and negative parts give finite measures.
  let μ := ρ.withDensity (fun x => ENNReal.ofReal (p x))
  let ν := ρ.withDensity (fun x => ENNReal.ofReal (n x))
  let : IsFiniteMeasure μ := isFiniteMeasure_withDensity hpf
  let : IsFiniteMeasure ν := isFiniteMeasure_withDensity hnf
  have weighted (f : E → ℝ) (hf : Integrable f ρ) (u : E) :
      Integrable (fun x => Complex.exp (Complex.I * (inner ℝ u x : ℂ)) *
        (f x : ℂ)) ρ := by
    apply hf.ofReal.bdd_mul (c := 1)
    · exact (by fun_prop : Continuous (fun x =>
        Complex.exp (Complex.I * (inner ℝ u x : ℂ)))).aestronglyMeasurable
    · exact ae_of_all _ (fun x => by simp [Complex.norm_exp])
  -- Vanishing of the signed transform equates the two characteristic functions.
  have heq : μ = ν := by
    apply Measure.ext_of_charFun
    funext u
    have split : ∀ x, h x = p x - n x := by
      intro x
      dsimp [p, n]
      by_cases hx : 0 ≤ h x
      · rw [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx)]; ring
      · rw [max_eq_right (le_of_not_ge hx), max_eq_left (neg_nonneg.mpr (le_of_not_ge hx))]; ring
    have hz := (hfourier u).2
    simp_rw [split, Complex.ofReal_sub, mul_sub] at hz
    rw [integral_sub (weighted p hp u) (weighted n hn u)] at hz
    have transform (f : E → ℝ) (hf : Integrable f ρ) (hf0 : ∀ x, 0 ≤ f x) :
        charFun (ρ.withDensity (fun x => ENNReal.ofReal (f x))) u =
          ∫ x, Complex.exp (Complex.I * (inner ℝ u x : ℂ)) * (f x : ℂ) ∂ρ := by
      rw [charFun_apply, integral_withDensity_eq_integral_toReal_smul₀
        hf.aestronglyMeasurable.aemeasurable.ennreal_ofReal
        (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
      apply integral_congr_ae
      exact ae_of_all _ (fun x => by
        dsimp only
        rw [ENNReal.toReal_ofReal (hf0 x), Complex.real_smul, real_inner_comm]
        simp only [mul_comm])
    rw [transform p hp hp0, transform n hn hn0]
    exact sub_eq_zero.mp hz
  -- Equality of finite density measures recovers equality of their densities.
  have hd := (withDensity_eq_iff hp.aestronglyMeasurable.aemeasurable.ennreal_ofReal
    hn.aestronglyMeasurable.aemeasurable.ennreal_ofReal hpf).mp heq
  filter_upwards [hd] with x hx
  have hx' : p x = n x := by
    simpa only [ENNReal.toReal_ofReal (hp0 x), ENNReal.toReal_ofReal (hn0 x)]
      using congrArg ENNReal.toReal hx
  change h x = 0
  dsimp [p, n] at hx'
  by_cases hx : 0 ≤ h x
  · rw [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx)] at hx'
    exact hx'
  · rw [max_eq_right (le_of_not_ge hx), max_eq_left (neg_nonneg.mpr (le_of_not_ge hx))] at hx'
    linarith

end HermiteSobolev
