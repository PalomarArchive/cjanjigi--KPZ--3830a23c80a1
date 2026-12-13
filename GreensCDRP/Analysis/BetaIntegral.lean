module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.Distributions.Beta
import GreensCDRP.Analysis.ArcsinIntegral

/-! # V1: a Beta-type integral, its scaling and its decay -/

@[expose] public section

namespace GreensCDRP

open MeasureTheory

private noncomputable def b (γ : ℝ) : ℝ :=
  ∫ v in Set.Ioo (0 : ℝ) 1, (1 - v) ^ (-(1 / 2 : ℝ)) * v ^ (γ - 1 / 2)

private lemma complex_kernel_re (γ x : ℝ) (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    (((x : ℂ) ^ (((γ + 1 / 2 : ℝ) - 1 : ℝ) : ℂ) *
      (1 - (x : ℂ)) ^ (((1 / 2 : ℝ) - 1 : ℝ) : ℂ))).re =
      (1 - x) ^ (-(1 / 2 : ℝ)) * x ^ (γ - 1 / 2) := by
  have hx0 : 0 ≤ x := hx.1.le
  have hx1 : 0 ≤ 1 - x := (sub_pos.mpr hx.2).le
  rw [show (1 : ℂ) - x = ((1 - x : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_cpow hx0, ← Complex.ofReal_cpow hx1]
  norm_cast
  rw [show γ + 1 / 2 - 1 = γ - 1 / 2 by ring,
    show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by ring]
  exact mul_comm _ _

private lemma complex_kernel_integrable (γ : ℝ) (hγ : -(1 / 2 : ℝ) < γ) :
    IntegrableOn (fun x : ℝ => (x : ℂ) ^ (((γ + 1 / 2 : ℝ) - 1 : ℝ) : ℂ) *
      (1 - (x : ℂ)) ^ (((1 / 2 : ℝ) - 1 : ℝ) : ℂ)) (Set.Ioo 0 1) := by
  apply (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (0 : ℝ) ≤ 1)).mp
  convert Complex.betaIntegral_convergent
    (u := ((γ + 1 / 2 : ℝ) : ℂ)) (v := ((1 / 2 : ℝ) : ℂ))
    (by simpa using (show 0 < γ + 1 / 2 by linarith)) (by norm_num) using 1
  push_cast
  rfl

/-- The Beta kernel used for `eq:rnchaos` is integrable when its exponent at zero
exceeds minus one. -/
theorem integrableOn_one_sub_rpow_mul_rpow (γ : ℝ) (hγ : -(1 / 2 : ℝ) < γ) :
    IntegrableOn (fun v : ℝ => (1 - v) ^ (-(1 / 2 : ℝ)) * v ^ (γ - 1 / 2)) (Set.Ioo 0 1) := by
  exact (complex_kernel_integrable γ hγ).re.congr_fun
    (fun x hx => complex_kernel_re γ x hx) measurableSet_Ioo

/-- The guarded Beta/Gamma normalization used for `eq:rnchaos`, together with
integrability of its real kernel. -/
theorem integrableOn_and_integral_one_sub_rpow_mul_rpow (γ : ℝ)
    (hγ : -(1 / 2 : ℝ) < γ) :
    IntegrableOn (fun v : ℝ => (1 - v) ^ (-(1 / 2 : ℝ)) * v ^ (γ - 1 / 2)) (Set.Ioo 0 1) ∧
      ∫ v in Set.Ioo (0 : ℝ) 1, (1 - v) ^ (-(1 / 2 : ℝ)) * v ^ (γ - 1 / 2) =
        Real.Gamma (γ + 1 / 2) * Real.Gamma (1 / 2) / Real.Gamma (γ + 1) := by
  refine ⟨integrableOn_one_sub_rpow_mul_rpow γ hγ, ?_⟩
  -- Identify the real kernel with the real part of the complex Beta kernel.
  change b γ = _
  have hpos : 0 < γ + 1 / 2 := by linarith
  calc
    b γ = ∫ x in Set.Ioo (0 : ℝ) 1,
        (((x : ℂ) ^ (((γ + 1 / 2 : ℝ) - 1 : ℝ) : ℂ) *
          (1 - (x : ℂ)) ^ (((1 / 2 : ℝ) - 1 : ℝ) : ℂ))).re := by
      exact setIntegral_congr_fun measurableSet_Ioo (fun x hx => (complex_kernel_re γ x hx).symm)
    _ = (∫ x in Set.Ioo (0 : ℝ) 1,
        (x : ℂ) ^ (((γ + 1 / 2 : ℝ) - 1 : ℝ) : ℂ) *
          (1 - (x : ℂ)) ^ (((1 / 2 : ℝ) - 1 : ℝ) : ℂ)).re := by
      exact integral_re (complex_kernel_integrable γ hγ)
    _ = (Complex.betaIntegral ((γ + 1 / 2 : ℝ) : ℂ) ((1 / 2 : ℝ) : ℂ)).re := by
      congr 1
      rw [Complex.betaIntegral, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
        integral_Ioc_eq_integral_Ioo]
      push_cast
      rfl
    _ = ProbabilityTheory.beta (γ + 1 / 2) (1 / 2) :=
      (ProbabilityTheory.beta_eq_betaIntegralReal _ _ hpos (by norm_num)).symm
    _ = _ := by
      unfold ProbabilityTheory.beta
      congr 2
      ring

private lemma scaled_kernel (u γ v : ℝ) (hu : 0 < u) (hv : v ∈ Set.Ioo (0 : ℝ) 1) :
    (u - u * v) ^ (-(1 / 2 : ℝ)) * (u * v) ^ (γ - 1 / 2) =
      u ^ (γ - 1) * ((1 - v) ^ (-(1 / 2 : ℝ)) * v ^ (γ - 1 / 2)) := by
  rw [show u - u * v = u * (1 - v) by ring,
    Real.mul_rpow hu.le (sub_pos.mpr hv.2).le, Real.mul_rpow hu.le hv.1.le,
    show γ - 1 = -(1 / 2 : ℝ) + (γ - 1 / 2) by ring, Real.rpow_add hu]
  ring

/-- Scaling of the Beta integral used for `eq:rnchaos`, with both integrability clauses. -/
theorem integrableOn_and_integral_sub_rpow_mul_rpow (u γ : ℝ) (hu : 0 < u)
    (hγ : -(1 / 2 : ℝ) < γ) :
    IntegrableOn (fun v : ℝ => (1 - v) ^ (-(1 / 2 : ℝ)) * v ^ (γ - 1 / 2)) (Set.Ioo 0 1) ∧
      IntegrableOn (fun r : ℝ => (u - r) ^ (-(1 / 2 : ℝ)) * r ^ (γ - 1 / 2)) (Set.Ioo 0 u) ∧
      ∫ r in Set.Ioo 0 u, (u - r) ^ (-(1 / 2 : ℝ)) * r ^ (γ - 1 / 2) =
        (∫ v in Set.Ioo (0 : ℝ) 1, (1 - v) ^ (-(1 / 2 : ℝ)) * v ^ (γ - 1 / 2)) * u ^ γ := by
  have hb := integrableOn_one_sub_rpow_mul_rpow γ hγ
  have hi : IntervalIntegrable
      (fun v : ℝ => (1 - v) ^ (-(1 / 2 : ℝ)) * v ^ (γ - 1 / 2)) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).mpr hb
  have hc : IntervalIntegrable (fun r : ℝ =>
      (1 - u⁻¹ * r) ^ (-(1 / 2 : ℝ)) * (u⁻¹ * r) ^ (γ - 1 / 2)) volume 0 u := by
    simpa using hi.comp_mul_left (c := u⁻¹)
  have hscaled : IntervalIntegrable
      (fun r : ℝ => (u - r) ^ (-(1 / 2 : ℝ)) * r ^ (γ - 1 / 2)) volume 0 u := by
    apply ((hc.const_mul (u ^ (γ - 1))).congr_uIoo)
    intro r hr
    rw [Set.uIoo_of_le hu.le] at hr
    have hv : u⁻¹ * r ∈ Set.Ioo (0 : ℝ) 1 := by
      constructor
      · exact mul_pos (inv_pos.mpr hu) hr.1
      · rw [inv_mul_eq_div, div_lt_one hu]
        exact hr.2
    simpa [hu.ne', mul_assoc] using (scaled_kernel u γ (u⁻¹ * r) hu hv).symm
  refine ⟨hb, (intervalIntegrable_iff_integrableOn_Ioo_of_le hu.le).mp hscaled, ?_⟩
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hu.le,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  calc
    (∫ r in 0..u, (u - r) ^ (-(1 / 2 : ℝ)) * r ^ (γ - 1 / 2)) =
        u * ∫ v in (0 : ℝ)..1,
          (u - u * v) ^ (-(1 / 2 : ℝ)) * (u * v) ^ (γ - 1 / 2) := by
      simpa only [mul_zero, mul_one, smul_eq_mul] using
        (intervalIntegral.smul_integral_comp_mul_left
          (fun r : ℝ => (u - r) ^ (-(1 / 2 : ℝ)) * r ^ (γ - 1 / 2)) u
          (a := 0) (b := 1)).symm
    _ = u * (u ^ (γ - 1) * ∫ v in (0 : ℝ)..1,
        (1 - v) ^ (-(1 / 2 : ℝ)) * v ^ (γ - 1 / 2)) := by
      congr 1
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr_Ioo_of_le (by norm_num)
        (fun v hv => scaled_kernel u γ v hu hv)
    _ = _ := by
      have hp : u * u ^ (γ - 1) = u ^ γ := by
        calc
          u * u ^ (γ - 1) = u ^ (1 : ℝ) * u ^ (γ - 1) := by rw [Real.rpow_one]
          _ = u ^ ((1 : ℝ) + (γ - 1)) := (Real.rpow_add hu _ _).symm
          _ = u ^ γ := by congr 1; ring
      rw [← mul_assoc, hp, mul_comm]

private lemma b_nonneg (γ : ℝ) : 0 ≤ b γ := by
  apply setIntegral_nonneg measurableSet_Ioo
  intro v hv
  exact mul_nonneg (Real.rpow_nonneg (sub_pos.mpr hv.2).le _)
    (Real.rpow_nonneg hv.1.le _)

private lemma b_antitone {a c : ℝ} (ha : -(1 / 2 : ℝ) < a) (hac : a ≤ c) : b c ≤ b a := by
  apply setIntegral_mono_on (integrableOn_one_sub_rpow_mul_rpow c (ha.trans_le hac))
    (integrableOn_one_sub_rpow_mul_rpow a ha) measurableSet_Ioo
  intro v hv
  apply mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge hv.1 hv.2.le (sub_le_sub_right hac (1 / 2)))
  exact Real.rpow_nonneg (sub_pos.mpr hv.2).le _

private lemma b_zero : b 0 = Real.pi := by
  rw [b, ← GreensCDRP.Analysis.integral_arcsinKernel 1 one_pos]
  refine setIntegral_congr_fun measurableSet_Ioo fun v hv => ?_
  have h0 : 0 ≤ v := hv.1.le
  have h1 : 0 ≤ 1 - v := (sub_pos.2 hv.2).le
  rw [zero_sub, ← Real.mul_rpow h1 h0, mul_comm (1 - v) v,
    Real.rpow_neg (mul_nonneg h0 h1), one_div, Real.sqrt_eq_rpow]
  simp only [one_div]

private lemma b_product (γ : ℝ) (hγ : 0 < γ) : b (γ - 1 / 2) * b γ * γ = Real.pi := by
  change (∫ v in Set.Ioo (0 : ℝ) 1,
    (1 - v) ^ (-(1 / 2 : ℝ)) * v ^ ((γ - 1 / 2) - 1 / 2)) *
    (∫ v in Set.Ioo (0 : ℝ) 1,
      (1 - v) ^ (-(1 / 2 : ℝ)) * v ^ (γ - 1 / 2)) * γ = Real.pi
  rw [(integrableOn_and_integral_one_sub_rpow_mul_rpow (γ - 1 / 2) (by linarith)).2,
    (integrableOn_and_integral_one_sub_rpow_mul_rpow γ (by linarith)).2]
  have h1 : γ - 1 / 2 + 1 / 2 = γ := by ring
  have h2 : γ - 1 / 2 + 1 = γ + 1 / 2 := by ring
  rw [h1, h2, Real.Gamma_add_one hγ.ne']
  have hg : Real.Gamma γ ≠ 0 := (Real.Gamma_pos_of_pos hγ).ne'
  have hh : Real.Gamma (γ + 1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  rw [Real.Gamma_one_half_eq]
  have hs := Real.sq_sqrt Real.pi_pos.le
  field_simp
  nlinarith

/-- Uniform inverse square-root decay of the Beta integral used for `lem:mombd`. -/
theorem exists_integral_one_sub_rpow_mul_rpow_le :
    ∃ C : ℝ, ∀ γ : ℝ, 0 ≤ γ →
      IntegrableOn (fun v : ℝ => (1 - v) ^ (-(1 / 2 : ℝ)) * v ^ (γ - 1 / 2)) (Set.Ioo 0 1) ∧
        ∫ v in Set.Ioo (0 : ℝ) 1, (1 - v) ^ (-(1 / 2 : ℝ)) * v ^ (γ - 1 / 2) ≤
          C * (1 + γ) ^ (-(1 / 2 : ℝ)) := by
  refine ⟨2 * Real.pi + 2, ?_⟩
  intro γ hγ
  refine ⟨integrableOn_one_sub_rpow_mul_rpow γ (by linarith), ?_⟩
  change b γ ≤ (2 * Real.pi + 2) * (1 + γ) ^ (-(1 / 2 : ℝ))
  have hb := b_nonneg γ
  have hspos : 0 < Real.sqrt (1 + γ) := Real.sqrt_pos.mpr (by linarith)
  have hs := Real.sq_sqrt (show 0 ≤ 1 + γ by linarith)
  have hbound : b γ * Real.sqrt (1 + γ) ≤ 2 * Real.pi + 2 := by
    by_cases hsmall : γ ≤ 1
    · have hm : b γ ≤ Real.pi := by
        simpa only [b_zero] using b_antitone (a := 0) (c := γ) (by norm_num) hγ
      have hsqrt : Real.sqrt (1 + γ) ≤ 2 := by nlinarith
      calc
        b γ * Real.sqrt (1 + γ) ≤ Real.pi * 2 :=
          mul_le_mul hm hsqrt hspos.le Real.pi_pos.le
        _ ≤ _ := by linarith
    · have hg : 1 ≤ γ := (lt_of_not_ge hsmall).le
      have hm : b γ ≤ b (γ - 1 / 2) := b_antitone (by linarith) (by linarith)
      have hprod := b_product γ (by linarith)
      have hsq : b γ ^ 2 * γ ≤ Real.pi := by
        have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm hb) hγ
        nlinarith
      have hp : (b γ * Real.sqrt (1 + γ)) ^ 2 ≤ 2 * Real.pi := by
        calc
          (b γ * Real.sqrt (1 + γ)) ^ 2 = b γ ^ 2 * (1 + γ) := by rw [mul_pow, hs]
          _ ≤ b γ ^ 2 * (2 * γ) := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
          _ ≤ 2 * Real.pi := by nlinarith
      nlinarith [Real.pi_pos, mul_nonneg hb hspos.le]
  rw [Real.rpow_neg (by linarith : 0 ≤ 1 + γ), ← Real.sqrt_eq_rpow, ← div_eq_mul_inv]
  exact (le_div_iff₀ hspos).mpr hbound

end GreensCDRP

end
