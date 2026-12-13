module

public import GreensCDRP.Frozen.Assumptions.HeatKernel
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import GreensCDRP.Computations.Provider.BridgeCrossTimeKernel
import GreensCDRP.Computations.Provider.BridgeSquareIntegral
import GreensCDRP.Computations.BridgeTimeParameterIntegral
import GreensCDRP.Analysis.ArcsinIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-!
# CDRP bridge cross-term bounds

The proof of `lem:withgap` uses the guarded parameter integral `J(h)`.
-/

@[expose] public section

namespace GreensCDRP.Provider

open MeasureTheory

private lemma prefactor_bounds (t h r : ℝ) (ht : 0 < t) (hh : 0 ≤ h)
    (hr : r ∈ Set.Ioo 0 t) :
    Real.sqrt (t + h) / (2 * Real.sqrt Real.pi) *
        (1 / Real.sqrt (r * (t + h - r))) ≤
      Real.sqrt (t * (t + h)) /
        Real.sqrt (2 * Real.pi * r * ((t + h) * (t - r) + t * (t + h - r))) ∧
    Real.sqrt (t * (t + h)) /
        Real.sqrt (2 * Real.pi * r * ((t + h) * (t - r) + t * (t + h - r))) ≤
      Real.sqrt t / (2 * Real.sqrt Real.pi) * (1 / Real.sqrt (r * (t - r))) := by
  have hr0 : 0 < r := hr.1
  have hs : 0 < t + h := by linarith
  have htr : 0 < t - r := sub_pos.mpr hr.2
  have hsr : 0 < t + h - r := by linarith
  have hD : 0 < (t + h) * (t - r) + t * (t + h - r) := by positivity
  have hp : 0 < Real.sqrt Real.pi := Real.sqrt_pos.2 Real.pi_pos
  have hn : 0 < Real.sqrt (t * (t + h)) := Real.sqrt_pos.2 (mul_pos ht hs)
  have hd : 0 < Real.sqrt (2 * Real.pi * r *
      ((t + h) * (t - r) + t * (t + h - r))) := by positivity
  have hk : 0 < Real.sqrt (r * (t - r)) := by positivity
  have hl : 0 < Real.sqrt (r * (t + h - r)) := by positivity
  have hn2 := Real.sq_sqrt (mul_pos ht hs).le
  have hd2 := Real.sq_sqrt (show 0 ≤ 2 * Real.pi * r *
      ((t + h) * (t - r) + t * (t + h - r)) by positivity)
  have hk2 := Real.sq_sqrt (mul_pos hr.1 htr).le
  have hl2 := Real.sq_sqrt (mul_pos hr.1 hsr).le
  have hp2 := Real.sq_sqrt Real.pi_nonneg
  have ht2 := Real.sq_sqrt ht.le
  have hs2 := Real.sq_sqrt hs.le
  constructor
  · have heq : Real.sqrt (t + h) / (2 * Real.sqrt Real.pi) *
        (1 / Real.sqrt (r * (t + h - r))) =
        Real.sqrt (t + h) / (2 * Real.sqrt Real.pi *
          Real.sqrt (r * (t + h - r))) := by field_simp
    rw [heq]
    apply (div_le_div_iff₀ (show 0 < 2 * Real.sqrt Real.pi *
        Real.sqrt (r * (t + h - r)) by positivity) hd).2
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    simp only [mul_pow, hs2, hd2, hn2, hp2, hl2]
    have hhrr : 0 ≤ 2 * Real.pi * r * (t + h) * r * h := by positivity
    nlinarith only [hhrr]
  · have heq : Real.sqrt t / (2 * Real.sqrt Real.pi) *
        (1 / Real.sqrt (r * (t - r))) =
        Real.sqrt t / (2 * Real.sqrt Real.pi * Real.sqrt (r * (t - r))) := by
      field_simp
    rw [heq]
    apply (div_le_div_iff₀ hd (show 0 < 2 * Real.sqrt Real.pi *
        Real.sqrt (r * (t - r)) by positivity)).2
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    simp only [mul_pow, ht2, hd2, hn2, hp2, hk2]
    have hhrr : 0 ≤ 2 * Real.pi * r * t * r * h := by positivity
    nlinarith only [hhrr]

private lemma exponent_bound (δ t h r x : ℝ) (hδ : 0 < δ) (hδt : δ ≤ t)
    (hh : 0 < h) (hr : r ∈ Set.Ioo 0 t) :
    x ^ 2 / (2 * t) * (h ^ 2 * r /
      ((t + h) * ((t + h) * (t - r) + t * (t + h - r)))) ≤
        x ^ 2 * h * r / (2 * δ ^ 3) := by
  have hr0 : 0 < r := hr.1
  have ht : 0 < t := lt_of_lt_of_le hδ hδt
  have hs : 0 < t + h := by linarith
  have htr : 0 < t - r := sub_pos.mpr hr.2
  have hsr : 0 < t + h - r := by linarith
  have hD : 0 < (t + h) * (t - r) + t * (t + h - r) := by positivity
  have hDlo : t * h ≤ (t + h) * (t - r) + t * (t + h - r) := by
    nlinarith [mul_nonneg hs.le htr.le]
  have hcube : δ ^ 3 ≤ t ^ 2 * (t + h) := by
    nlinarith [mul_nonneg (sq_nonneg t) hh.le,
      mul_nonneg (sub_nonneg.mpr hδt) (show 0 ≤ t ^ 2 + t * δ + δ ^ 2 by positivity)]
  have hden : δ ^ 3 * h ≤ t * (t + h) *
      ((t + h) * (t - r) + t * (t + h - r)) := by
    nlinarith [mul_le_mul_of_nonneg_left hDlo (mul_pos ht hs).le,
      mul_le_mul_of_nonneg_right hcube hh.le]
  have heq : x ^ 2 / (2 * t) * (h ^ 2 * r /
      ((t + h) * ((t + h) * (t - r) + t * (t + h - r)))) =
      x ^ 2 * h ^ 2 * r / (2 * t * (t + h) *
        ((t + h) * (t - r) + t * (t + h - r))) := by
    field_simp [ne_of_gt ht, ne_of_gt hs, ne_of_gt hD]
  rw [heq]
  apply (div_le_div_iff₀ (show 0 < 2 * t * (t + h) *
      ((t + h) * (t - r) + t * (t + h - r)) by positivity)
      (show 0 < 2 * δ ^ 3 by positivity)).2
  nlinarith [mul_le_mul_of_nonneg_left hden (show 0 ≤ x ^ 2 * h * r by positivity)]

/-- The calculation in `lem:withgap` holds for every positive lower gap.
The two integrability conclusions include the zero-increment case. -/
theorem integral_bridge_mul_bridge_time_bounds_of_pos :
    ∀ δ t h T : ℝ, 0 < δ → δ ≤ t → t ≤ t + h → t + h ≤ T → ∀ x : ℝ,
      (∀ r ∈ Set.Ioo 0 t,
        Integrable (fun z : ℝ =>
          heat (t + h - r) (x - z) * heat r z / heat (t + h) x *
            (heat (t - r) (x - z) * heat r z / heat t x))) ∧
      IntegrableOn
        (fun r : ℝ => ∫ z : ℝ,
          heat (t + h - r) (x - z) * heat r z / heat (t + h) x *
            (heat (t - r) (x - z) * heat r z / heat t x))
        (Set.Ioo 0 t) ∧
      Real.sqrt (Real.pi * t) / 2 - T / (δ * Real.sqrt Real.pi) * Real.sqrt h -
          h * (Real.sqrt Real.pi * T ^ (3 / 2 : ℝ) / (8 * δ ^ 3)) * x ^ 2 ≤
        (∫ r in Set.Ioo 0 t, ∫ z : ℝ,
          heat (t + h - r) (x - z) * heat r z / heat (t + h) x *
            (heat (t - r) (x - z) * heat r z / heat t x)) ∧
      (∫ r in Set.Ioo 0 t, ∫ z : ℝ,
          heat (t + h - r) (x - z) * heat r z / heat (t + h) x *
            (heat (t - r) (x - z) * heat r z / heat t x)) ≤
        Real.sqrt (Real.pi * t) / 2 := by
  intro δ t h T hδ hδt hth hT x
  have ht : 0 < t := lt_of_lt_of_le hδ hδt
  have hh : 0 ≤ h := by linarith
  by_cases hh0 : h = 0
  · subst h
    obtain ⟨hinner, houter, hvalue⟩ := GreensCDRP.Provider.integral_bridge_sq t ht x
    have heq : (fun r : ℝ => ∫ z : ℝ,
        heat (t + 0 - r) (x - z) * heat r z / heat (t + 0) x *
          (heat (t - r) (x - z) * heat r z / heat t x)) =
        (fun r : ℝ => ∫ z : ℝ,
          heat (t - r) (x - z) ^ 2 * heat r z ^ 2 / heat t x ^ 2) := by
      funext r
      congr 1
      funext z
      simp only [add_zero]
      ring
    constructor
    · intro r hr
      convert hinner r hr using 1
      funext z
      simp only [add_zero]
      ring
    rw [heq]
    refine ⟨houter, ?_, ?_⟩
    · simpa only [Real.sqrt_zero, mul_zero, zero_mul, sub_zero, mul_comm] using hvalue.ge
    · simpa only [mul_comm] using hvalue.le
  have hhpos : 0 < h := lt_of_le_of_ne hh (Ne.symm hh0)
  let F : ℝ → ℝ := fun r => Real.sqrt (t * (t + h)) /
    Real.sqrt (2 * Real.pi * r * ((t + h) * (t - r) + t * (t + h - r))) *
    Real.exp (-(x ^ 2 / (2 * t) *
      (h ^ 2 * r / ((t + h) * ((t + h) * (t - r) + t * (t + h - r))))))
  let B : ℝ → ℝ := fun r => Real.sqrt t / (2 * Real.sqrt Real.pi) *
    (1 / Real.sqrt (r * (t - r)))
  have hpoint : ∀ r ∈ Set.Ioo 0 t,
      (∫ z : ℝ, heat (t + h - r) (x - z) * heat r z / heat (t + h) x *
        (heat (t - r) (x - z) * heat r z / heat t x)) = F r := by
    intro r hr
    rw [(GreensCDRP.Provider.integral_bridge_mul_bridge_at_two_end_times t ht h hhpos x r).2,
      Set.indicator_of_mem hr, mul_one]
  have hB : IntegrableOn B (Set.Ioo 0 t) :=
    (GreensCDRP.Analysis.arcsinKernel_integrableOn t ht).const_mul _
  have hFnonneg : ∀ r : ℝ, 0 ≤ F r := by intro r; dsimp [F]; positivity
  have hupper : ∀ r ∈ Set.Ioo 0 t, F r ≤ B r := by
    intro r hr
    have hr0 : 0 < r := hr.1
    have htr : 0 < t - r := sub_pos.mpr hr.2
    have hsr : 0 < t + h - r := by linarith
    have hs : 0 < t + h := by linarith
    have hD : 0 < (t + h) * (t - r) + t * (t + h - r) := by positivity
    have hexp : Real.exp (-(x ^ 2 / (2 * t) *
        (h ^ 2 * r / ((t + h) * ((t + h) * (t - r) + t * (t + h - r)))))) ≤ 1 := by
      apply Real.exp_le_one_iff.mpr
      have : 0 ≤ x ^ 2 / (2 * t) *
          (h ^ 2 * r / ((t + h) * ((t + h) * (t - r) + t * (t + h - r)))) := by positivity
      linarith
    exact le_trans (mul_le_of_le_one_right (by positivity) hexp)
      (prefactor_bounds t h r ht hh hr).2
  have hF : IntegrableOn F (Set.Ioo 0 t) := by
    apply hB.mono_nonneg
    · apply Measurable.aestronglyMeasurable
      dsimp [F]
      fun_prop
    · exact Filter.Eventually.of_forall hFnonneg
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      exact hupper r hr
  have hBeval : (∫ r in Set.Ioo 0 t, B r) = Real.sqrt (Real.pi * t) / 2 := by
    dsimp [B]
    rw [integral_const_mul, GreensCDRP.Analysis.integral_arcsinKernel t ht]
    rw [Real.sqrt_mul Real.pi_nonneg]
    have hp := Real.sq_sqrt Real.pi_nonneg
    have hp0 : Real.sqrt Real.pi ≠ 0 := ne_of_gt (Real.sqrt_pos.2 Real.pi_pos)
    field_simp [hp0]
    nlinarith
  constructor
  · intro r _hr
    exact (GreensCDRP.Provider.integral_bridge_mul_bridge_at_two_end_times t ht h hhpos x r).1
  have hEq : Set.EqOn
      (fun r : ℝ => ∫ z : ℝ, heat (t + h - r) (x - z) * heat r z / heat (t + h) x *
        (heat (t - r) (x - z) * heat r z / heat t x)) F (Set.Ioo 0 t) := hpoint
  constructor
  · exact (integrableOn_congr_fun hEq measurableSet_Ioo).mpr hF
  have hIntEq : (∫ r in Set.Ioo 0 t, ∫ z : ℝ,
      heat (t + h - r) (x - z) * heat r z / heat (t + h) x *
        (heat (t - r) (x - z) * heat r z / heat t x)) = ∫ r in Set.Ioo 0 t, F r := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    exact hpoint r hr
  rw [hIntEq]
  constructor
  · -- lem:withgap: compare the cross term with the source's J(h).
    let a : ℝ := x^2/(2*δ^3)
    have ha : 0 ≤ a := by dsimp [a]; positivity
    have hJ := BridgeTimeParameterIntegral.integrableOn_integrand t ht a ha h hh
    have hJle : BridgeTimeParameterIntegral.J t ht a ha h hh ≤ ∫ r in Set.Ioo 0 t, F r := by
      unfold BridgeTimeParameterIntegral.J
      rw [← integral_const_mul]
      apply integral_mono_ae (hJ.const_mul _) hF
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      have hr0 := hr.1
      have hp := (prefactor_bounds t h r ht hh hr).1
      have he := Real.exp_le_exp.mpr (neg_le_neg (exponent_bound δ t h r x hδ hδt hhpos hr))
      have hn : 0 ≤ Real.sqrt (t+h)/(2*Real.sqrt Real.pi) *
          (1/Real.sqrt (r*(t+h-r))) := by positivity
      calc
        _ = (Real.sqrt (t+h)/(2*Real.sqrt Real.pi) *
            (1/Real.sqrt (r*(t+h-r)))) * Real.exp (-(x^2*h*r/(2*δ^3))) := by
          have heq : -a*h*r = -(x^2*h*r/(2*δ^3)) := by dsimp [a]; ring
          rw [heq]
          ring
        _ ≤ F r := mul_le_mul hp he (Real.exp_nonneg _) (hn.trans hp)
    -- Domination at zero, differentiation, and integration give the lower bound for J.
    have hlower := BridgeTimeParameterIntegral.lower_bound δ t a h T hδ hδt ha hh hT
    have hcoef : h*(a*Real.sqrt Real.pi*T^(3/2 : ℝ)/4) =
        h*(Real.sqrt Real.pi*T^(3/2 : ℝ)/(8*δ^3))*x^2 := by
      dsimp [a]
      ring
    rw [hcoef] at hlower
    exact hlower.trans hJle
  · rw [← hBeval]
    apply integral_mono_ae hF hB
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    exact hupper r hr

/-- The CDRP cross-term bounds of `lem:withgap`, with the original gap range. -/
theorem integral_bridge_mul_bridge_time_bounds :
    ∀ δ t h T : ℝ, δ < 1 → 0 < δ → δ ≤ t → t ≤ t + h → t + h ≤ T → 1 < T → ∀ x : ℝ,
      (∀ r ∈ Set.Ioo 0 t,
        Integrable (fun z : ℝ =>
          heat (t + h - r) (x - z) * heat r z / heat (t + h) x *
            (heat (t - r) (x - z) * heat r z / heat t x))) ∧
      IntegrableOn
        (fun r : ℝ => ∫ z : ℝ,
          heat (t + h - r) (x - z) * heat r z / heat (t + h) x *
            (heat (t - r) (x - z) * heat r z / heat t x))
        (Set.Ioo 0 t) ∧
      Real.sqrt (Real.pi * t) / 2 - T / (δ * Real.sqrt Real.pi) * Real.sqrt h -
          h * (Real.sqrt Real.pi * T ^ (3 / 2 : ℝ) / (8 * δ ^ 3)) * x ^ 2 ≤
        (∫ r in Set.Ioo 0 t, ∫ z : ℝ,
          heat (t + h - r) (x - z) * heat r z / heat (t + h) x *
            (heat (t - r) (x - z) * heat r z / heat t x)) ∧
      (∫ r in Set.Ioo 0 t, ∫ z : ℝ,
          heat (t + h - r) (x - z) * heat r z / heat (t + h) x *
            (heat (t - r) (x - z) * heat r z / heat t x)) ≤
        Real.sqrt (Real.pi * t) / 2 := by
  intro δ t h T _hδ1 hδ hδt hth hT _hT1 x
  exact integral_bridge_mul_bridge_time_bounds_of_pos δ t h T hδ hδt hth hT x

end GreensCDRP.Provider

end
