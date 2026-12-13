module

public import GreensCDRP.GaussianAdapters.HeatKernel
public import GreensCDRP.Frozen.Assumptions.HeatKernel
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import GreensCDRP.Analysis.BetaIntegral
import GreensCDRP.Computations.Provider.HeatSquareIntegral
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# V2: the one-step identity for the squared heat kernel

Interface of helper item V2 (Run 035 plan, revision 2.1, §4.4, `[RF-RN3]`). For `γ > -1/2`,

`∫_s^t ∫ ρ(t - r, x - z)² ρ(r - s, z - y)² (r - s)^γ dz dr
  = ρ(t - s, x - y)² (t - s)^{γ + 1/2} b(γ) / (2 √π)`,

with `b(γ) = ∫₀¹ (1 - v)^{-1/2} v^{γ - 1/2} dv` written inline, together with the integrability
of the integrand of `b(γ)`. When `t ≤ s` both sides vanish, so no order between `s` and `t` is
assumed. The space step is `lem:int2` (`integral_heat_sq_mul_heat_sq_div_heat_sq`, PROVED, used by
plain import in the proof); the time step is V1. No convolution-power object is introduced.
-/

@[expose] public section

namespace GreensCDRP

open MeasureTheory

private theorem space_step_calib (s y t x r : ℝ) (hsr : s < r) (hrt : r < t) :
    Integrable (fun z : ℝ => heat (t - r) (x - z) ^ 2 * heat (r - s) (z - y) ^ 2) ∧
      ∫ z, heat (t - r) (x - z) ^ 2 * heat (r - s) (z - y) ^ 2 =
        heat (t - s) (x - y) ^ 2 *
          (Real.sqrt (t - s) / (2 * Real.sqrt (Real.pi * (t - r) * (r - s)))) := by
  have hts : 0 < t - s := by linarith
  have h2 := GreensCDRP.Provider.integral_heat_sq_mul_heat_sq_div_heat_sq (t - s) hts (x - y) (r - s)
  have hsub : t - s - (r - s) = t - r := by ring
  have hmem : r - s ∈ Set.Ioo 0 (t - s) := ⟨by linarith, by linarith⟩
  rw [hsub, Set.indicator_of_mem hmem, mul_one] at h2
  have hc : 0 < heat (t - s) (x - y) ^ 2 := pow_pos (HeatKernel.heat_pos hts _) 2
  have hval : 0 < Real.sqrt (t - s) / (2 * Real.sqrt (Real.pi * (t - r) * (r - s))) :=
    div_pos (Real.sqrt_pos.2 hts) (mul_pos two_pos (Real.sqrt_pos.2
      (mul_pos (mul_pos Real.pi_pos (by linarith)) (by linarith))))
  have htr : (fun z : ℝ => heat (t - r) (x - z) ^ 2 * heat (r - s) (z - y) ^ 2) =
      fun z => heat (t - r) (x - y - (z - y)) ^ 2 * heat (r - s) (z - y) ^ 2 := by
    funext z
    ring_nf
  have hshift : ∫ z, heat (t - r) (x - z) ^ 2 * heat (r - s) (z - y) ^ 2 =
      ∫ z, heat (t - r) (x - y - z) ^ 2 * heat (r - s) z ^ 2 := by
    rw [htr]
    exact integral_sub_right_eq_self
      (fun z => heat (t - r) (x - y - z) ^ 2 * heat (r - s) z ^ 2) y
  have hdiv : ∫ z, heat (t - r) (x - y - z) ^ 2 * heat (r - s) z ^ 2 =
      heat (t - s) (x - y) ^ 2 *
        (Real.sqrt (t - s) / (2 * Real.sqrt (Real.pi * (t - r) * (r - s)))) := by
    have hne : heat (t - s) (x - y) ≠ 0 := (HeatKernel.heat_pos hts _).ne'
    rw [← h2, integral_div]
    field_simp
  refine ⟨?_, hshift.trans hdiv⟩
  by_contra hni
  have h0 : ∫ z, heat (t - r) (x - z) ^ 2 * heat (r - s) (z - y) ^ 2 = 0 := integral_undef hni
  rw [hshift, hdiv] at h0
  exact (mul_pos hc hval).ne' h0


/-- V2. One-step identity: the space-time integral of `ρ(t - r, x - z)² ρ(r - s, z - y)²` against
`(r - s)^γ` is `ρ(t - s, x - y)² (t - s)^{γ + 1/2} b(γ) / (2 √π)`, for `γ > -1/2` (`eq:rnchaos`). -/
theorem lintegral_heat_sq_mul_heat_sq_rpow (s y t x γ : ℝ) (hγ : -(1 / 2 : ℝ) < γ) :
    IntegrableOn (fun v : ℝ => (1 - v) ^ (-(1 / 2 : ℝ)) * v ^ (γ - 1 / 2)) (Set.Ioo 0 1) ∧
      ∫⁻ r in Set.Ioo s t, ∫⁻ z, ENNReal.ofReal
          (heat (t - r) (x - z) ^ 2 * heat (r - s) (z - y) ^ 2 * (r - s) ^ γ) =
        ENNReal.ofReal (heat (t - s) (x - y) ^ 2 * (t - s) ^ (γ + 1 / 2) /
          (2 * Real.sqrt Real.pi) *
            ∫ v in Set.Ioo (0 : ℝ) 1, (1 - v) ^ (-(1 / 2 : ℝ)) * v ^ (γ - 1 / 2)) := by
  refine ⟨integrableOn_one_sub_rpow_mul_rpow γ hγ, ?_⟩
  by_cases hst : s < t
  · have hu : 0 < t - s := sub_pos.mpr hst
    let C := heat (t - s) (x - y) ^ 2 * Real.sqrt (t - s) / (2 * Real.sqrt Real.pi)
    let f := fun r : ℝ => (t - s - r) ^ (-(1 / 2 : ℝ)) * r ^ (γ - 1 / 2)
    have hv := integrableOn_and_integral_sub_rpow_mul_rpow (t - s) γ hu hγ
    have hi : IntervalIntegrable f volume 0 (t - s) :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hu.le).mpr hv.2.1
    have hshift : IntegrableOn (fun r => f (r - s)) (Set.Ioo s t) := by
      apply (intervalIntegrable_iff_integrableOn_Ioo_of_le hst.le).mp
      simpa only [zero_add, sub_add_cancel] using hi.comp_sub_right s
    have htime : ∫ r in Set.Ioo s t, f (r - s) =
        (∫ v in Set.Ioo (0 : ℝ) 1, (1 - v) ^ (-(1 / 2 : ℝ)) * v ^ (γ - 1 / 2)) * (t - s) ^ γ := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hst.le,
        intervalIntegral.integral_comp_sub_right, sub_self,
        intervalIntegral.integral_of_le hu.le, integral_Ioc_eq_integral_Ioo]
      exact hv.2.2
    have hC : 0 ≤ C := by dsimp [C]; positivity
    have hinner : ∀ r ∈ Set.Ioo s t, (∫⁻ z, ENNReal.ofReal
        (heat (t - r) (x - z) ^ 2 * heat (r - s) (z - y) ^ 2 * (r - s) ^ γ)) =
        ENNReal.ofReal (C * f (r - s)) := by
      intro r hr
      have ha : 0 < t - r := sub_pos.mpr hr.2
      have hb : 0 < r - s := sub_pos.mpr hr.1
      obtain ⟨hiz, hez⟩ := space_step_calib s y t x r hr.1 hr.2
      rw [← ofReal_integral_eq_lintegral_ofReal (hiz.mul_const ((r - s) ^ γ))
        (Filter.Eventually.of_forall (fun z => mul_nonneg
          (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (Real.rpow_nonneg hb.le _))),
        integral_mul_const, hez]
      congr 1
      dsimp [C, f]
      rw [show t - s - (r - s) = t - r by ring,
        Real.sqrt_mul (mul_nonneg Real.pi_pos.le ha.le), Real.sqrt_mul Real.pi_pos.le,
        Real.rpow_neg ha.le, ← Real.sqrt_eq_rpow]
      have hp : (r - s) ^ (γ - 1 / 2) = (r - s) ^ γ / Real.sqrt (r - s) := by
        rw [show γ - 1 / 2 = γ + -(1 / 2 : ℝ) by ring, Real.rpow_add hb, Real.rpow_neg hb.le,
          ← Real.sqrt_eq_rpow, div_eq_mul_inv]
      rw [hp]
      ring
    rw [setLIntegral_congr_fun measurableSet_Ioo hinner,
      ← ofReal_integral_eq_lintegral_ofReal (hshift.const_mul C)
        ((ae_restrict_mem measurableSet_Ioo).mono (fun r hr =>
          mul_nonneg hC (mul_nonneg
            (Real.rpow_nonneg (by linarith [hr.2]) _) (Real.rpow_nonneg (sub_pos.mpr hr.1).le _)))),
      integral_const_mul, htime]
    congr 1
    have hp : Real.sqrt (t - s) * (t - s) ^ γ = (t - s) ^ (γ + 1 / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hu]
      congr 1
      ring
    dsimp [C]
    calc
      _ = (heat (t - s) (x - y) ^ 2 / (2 * Real.sqrt Real.pi)) *
          (Real.sqrt (t - s) * (t - s) ^ γ) *
          (∫ v in Set.Ioo (0 : ℝ) 1, (1 - v) ^ (-(1 / 2 : ℝ)) * v ^ (γ - 1 / 2)) := by ring
      _ = _ := by rw [hp]; ring
  · have hempty : Set.Ioo s t = ∅ := Set.Ioo_eq_empty hst
    have hh : heat (t - s) (x - y) = 0 := by
      unfold heat
      rw [Set.indicator_of_notMem (show t - s ∉ Set.Ioi (0 : ℝ) by
        simp only [Set.mem_Ioi]; linarith)]
      ring
    simp [hempty, hh]


end GreensCDRP

end
