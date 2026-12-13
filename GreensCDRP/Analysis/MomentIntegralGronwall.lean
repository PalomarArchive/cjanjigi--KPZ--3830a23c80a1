module

public import GreensCDRP.Analysis.ArcsinIntegral
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Order.Floor

/-!
# Run 071 item mom_M5a: integral Gronwall inequality

Calibration: a complete proof of the interface, with no message at the same module path.

Origin: Run 074 intake audit IMb
-/

open MeasureTheory

public section

namespace GreensCDRP

/-- The square of the half-convolution kernel is the constant pi. -/
theorem integrableOn_integral_half_kernel (t : ℝ) (ht : 0 < t) :
    IntegrableOn (fun r => (1 / Real.sqrt (t - r)) * (1 / Real.sqrt r))
      (Set.Ioo 0 t) ∧
    (∫ r in Set.Ioo 0 t, (1 / Real.sqrt (t - r)) * (1 / Real.sqrt r)) =
      Real.pi := by
  have heq : (fun r : ℝ => (1 / Real.sqrt (t - r)) * (1 / Real.sqrt r))
      =ᵐ[volume.restrict (Set.Ioo 0 t)]
      (fun r => 1 / Real.sqrt (r * (t - r))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    simp only [one_div]
    rw [← mul_inv,
      ← Real.sqrt_mul (sub_pos.mpr hr.2).le, mul_comm (t - r) r]
  exact ⟨(integrable_congr heq).mpr
      (GreensCDRP.Analysis.arcsinKernel_integrableOn t ht),
    (integral_congr_ae heq).trans (GreensCDRP.Analysis.integral_arcsinKernel t ht)⟩

/-- The exact solution `A e^{Bt}` of the integral equation `g = A + B ∫₀ᵗ g`. -/
private theorem const_add_mul_integral_exp_calib (A B t : ℝ) (ht : 0 ≤ t) :
    A + B * ∫ r in Set.Ioo 0 t, A * Real.exp (B * r) = A * Real.exp (B * t) := by
  have hderiv : ∀ x ∈ Set.uIcc 0 t,
      HasDerivAt (fun r : ℝ => Real.exp (B * r)) (B * Real.exp (B * x)) x := by
    intro x _
    exact (((hasDerivAt_id' x).const_mul B).exp).congr_deriv (by ring)
  have hint : IntervalIntegrable (fun r : ℝ => B * Real.exp (B * r)) volume 0 t :=
    (by fun_prop : Continuous fun r : ℝ => B * Real.exp (B * r)).intervalIntegrable 0 t
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have key : B * ∫ r in (0 : ℝ)..t, A * Real.exp (B * r) =
      A * (Real.exp (B * t) - 1) := by
    rw [intervalIntegral.integral_const_mul, ← mul_assoc, mul_comm B A, mul_assoc,
      ← intervalIntegral.integral_const_mul, hftc, mul_zero, Real.exp_zero]
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht, key]
  ring

/-- An integral Gronwall inequality that needs no continuity of the bounded function. -/
theorem integral_gronwall_le_of_integrable (T A B : ℝ) (h : ℝ → ℝ)
    (hB : 0 ≤ B)
    (hi : IntegrableOn h (Set.Ioo 0 T))
    (hb : ∀ t ∈ Set.Ioc (0 : ℝ) T,
      h t ≤ A + B * ∫ r in Set.Ioo 0 t, h r) :
    ∀ t ∈ Set.Ioc (0 : ℝ) T, h t ≤ A * Real.exp (B * t) := by
  have hcont : Continuous fun r : ℝ => A * Real.exp (B * r) := by fun_prop
  have hsub : ∀ s ∈ Set.Ioc (0 : ℝ) T, Set.Ioo 0 s ⊆ Set.Ioo 0 T :=
    fun s hs => Set.Ioo_subset_Ioo_right hs.2
  -- `u = h - A e^{B·}` and its positive part `w`
  have huT : IntegrableOn (fun r => h r - A * Real.exp (B * r)) (Set.Ioo 0 T) :=
    hi.sub (hcont.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self)
  have hwT : IntegrableOn (fun r => max (h r - A * Real.exp (B * r)) 0) (Set.Ioo 0 T) :=
    huT.pos_part
  have hw0 : ∀ r, 0 ≤ max (h r - A * Real.exp (B * r)) 0 := fun r => le_max_right _ _
  -- the homogeneous Volterra inequality for `w`
  have hwv : ∀ s ∈ Set.Ioc (0 : ℝ) T, max (h s - A * Real.exp (B * s)) 0 ≤
      B * ∫ r in Set.Ioo 0 s, max (h r - A * Real.exp (B * r)) 0 := by
    intro s hs
    have hhs : IntegrableOn h (Set.Ioo 0 s) := hi.mono_set (hsub s hs)
    have hes : IntegrableOn (fun r => A * Real.exp (B * r)) (Set.Ioo 0 s) :=
      hcont.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
    have hus : IntegrableOn (fun r => h r - A * Real.exp (B * r)) (Set.Ioo 0 s) :=
      huT.mono_set (hsub s hs)
    have hws : IntegrableOn (fun r => max (h r - A * Real.exp (B * r)) 0) (Set.Ioo 0 s) :=
      hwT.mono_set (hsub s hs)
    have h1 := hb s hs
    have h2 := const_add_mul_integral_exp_calib A B s hs.1.le
    have h3 : ∫ r in Set.Ioo 0 s, (h r - A * Real.exp (B * r)) =
        (∫ r in Set.Ioo 0 s, h r) - ∫ r in Set.Ioo 0 s, A * Real.exp (B * r) :=
      integral_sub hhs hes
    have hu_le : h s - A * Real.exp (B * s) ≤
        B * ∫ r in Set.Ioo 0 s, (h r - A * Real.exp (B * r)) := by
      rw [h3, mul_sub]
      linarith
    have hmono : ∫ r in Set.Ioo 0 s, (h r - A * Real.exp (B * r)) ≤
        ∫ r in Set.Ioo 0 s, max (h r - A * Real.exp (B * r)) 0 :=
      setIntegral_mono_on hus hws measurableSet_Ioo (fun r _ => le_max_left _ _)
    have hnonneg : 0 ≤ ∫ r in Set.Ioo 0 s, max (h r - A * Real.exp (B * r)) 0 :=
      setIntegral_nonneg measurableSet_Ioo (fun r _ => hw0 r)
    exact max_le (hu_le.trans (mul_le_mul_of_nonneg_left hmono hB)) (mul_nonneg hB hnonneg)
  -- iterate: `w s ≤ K B (B s)^n / n!`
  have hiter : ∀ n : ℕ, ∀ s ∈ Set.Ioc (0 : ℝ) T,
      max (h s - A * Real.exp (B * s)) 0 ≤
        (∫ r in Set.Ioo 0 T, max (h r - A * Real.exp (B * r)) 0) * B *
          ((B * s) ^ n / (n.factorial : ℝ)) := by
    intro n
    induction n with
    | zero =>
      intro s hs
      have hle : ∫ r in Set.Ioo 0 s, max (h r - A * Real.exp (B * r)) 0 ≤
          ∫ r in Set.Ioo 0 T, max (h r - A * Real.exp (B * r)) 0 :=
        setIntegral_mono_set hwT (ae_of_all _ hw0) (LE.le.eventuallySubset (hsub s hs))
      calc max (h s - A * Real.exp (B * s)) 0
          ≤ B * ∫ r in Set.Ioo 0 T, max (h r - A * Real.exp (B * r)) 0 :=
            (hwv s hs).trans (mul_le_mul_of_nonneg_left hle hB)
        _ = (∫ r in Set.Ioo 0 T, max (h r - A * Real.exp (B * r)) 0) * B *
            ((B * s) ^ 0 / ((0 : ℕ).factorial : ℝ)) := by
          simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one]
          ring
    | succ n ih =>
      intro s hs
      have hws : IntegrableOn (fun r => max (h r - A * Real.exp (B * r)) 0) (Set.Ioo 0 s) :=
        hwT.mono_set (hsub s hs)
      have hfac : (n.factorial : ℝ) ≠ 0 := by positivity
      have hcb : IntegrableOn (fun r : ℝ =>
          (∫ r in Set.Ioo 0 T, max (h r - A * Real.exp (B * r)) 0) * B *
            ((B * r) ^ n / (n.factorial : ℝ))) (Set.Ioo 0 s) :=
        (by fun_prop : Continuous fun r : ℝ =>
          (∫ r in Set.Ioo 0 T, max (h r - A * Real.exp (B * r)) 0) * B *
            ((B * r) ^ n / (n.factorial : ℝ))).integrableOn_Icc.mono_set
          Set.Ioo_subset_Icc_self
      have hle : ∫ r in Set.Ioo 0 s, max (h r - A * Real.exp (B * r)) 0 ≤
          ∫ r in Set.Ioo 0 s, (∫ r in Set.Ioo 0 T, max (h r - A * Real.exp (B * r)) 0) * B *
            ((B * r) ^ n / (n.factorial : ℝ)) :=
        setIntegral_mono_on hws hcb measurableSet_Ioo
          (fun r hr => ih r ⟨hr.1, hr.2.le.trans hs.2⟩)
      have hfun : (fun r : ℝ =>
          (∫ r in Set.Ioo 0 T, max (h r - A * Real.exp (B * r)) 0) * B *
            ((B * r) ^ n / (n.factorial : ℝ))) =
          fun r : ℝ => ((∫ r in Set.Ioo 0 T, max (h r - A * Real.exp (B * r)) 0) * B *
            B ^ n / (n.factorial : ℝ)) * r ^ n := by
        funext r
        rw [mul_pow]
        ring
      have hpow : ∫ r in Set.Ioo 0 s, r ^ n = s ^ (n + 1) / ((n : ℝ) + 1) := by
        rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hs.1.le,
          integral_pow]
        simp
      rw [hfun, integral_const_mul, hpow] at hle
      refine (hwv s hs).trans ((mul_le_mul_of_nonneg_left hle hB).trans (le_of_eq ?_))
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
      field_simp
      ring
  intro t ht
  have hlim : Filter.Tendsto (fun n : ℕ =>
      (∫ r in Set.Ioo 0 T, max (h r - A * Real.exp (B * r)) 0) * B *
        ((B * t) ^ n / (n.factorial : ℝ))) Filter.atTop
      (nhds ((∫ r in Set.Ioo 0 T, max (h r - A * Real.exp (B * r)) 0) * B * 0)) :=
    (FloorSemiring.tendsto_pow_div_factorial_atTop (B * t)).const_mul _
  have hw : max (h t - A * Real.exp (B * t)) 0 ≤
      (∫ r in Set.Ioo 0 T, max (h r - A * Real.exp (B * r)) 0) * B * 0 :=
    ge_of_tendsto' hlim (fun n => hiter n t ht)
  rw [mul_zero] at hw
  linarith [le_max_left (h t - A * Real.exp (B * t)) 0]

end GreensCDRP

end
