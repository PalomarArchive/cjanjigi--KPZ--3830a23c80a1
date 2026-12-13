module

public import GreensCDRP.Frozen.Assumptions.HeatKernel
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import GreensCDRP.Computations.BridgeCrossTimeEndpoint
import GreensCDRP.Computations.Provider.BridgeSquareIntegral
import GreensCDRP.Computations.Provider.BridgeSquareHead
import GreensCDRP.Computations.Provider.BridgeIncrementNearZero
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

/-!
# CDRP bridge time increments

The printed proof of arXiv:2208.11255v3, prop:nogap, with the horizon and
cross-term factors corrected as in amended D9, and the unit gap restored as in E9.
-/

@[expose] public section

namespace GreensCDRP.Provider

open MeasureTheory

private lemma increment_gap (δ t h x T : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hδt : δ ≤ t) (hh : 0 < h) (hT : 1 < T) (hst : t + h ≤ T) :
    (∀ r ∈ Set.Ioo 0 t, Integrable (fun z : ℝ =>
      (heat (t+h-r) (x-z) * heat r z / heat (t+h) x -
        heat (t-r) (x-z) * heat r z / heat t x)^2)) ∧
    IntegrableOn (fun r : ℝ => ∫ z : ℝ,
      (heat (t+h-r) (x-z) * heat r z / heat (t+h) x -
        heat (t-r) (x-z) * heat r z / heat t x)^2) (Set.Ioo 0 t) ∧
    (∫ r in Set.Ioo 0 t, ∫ z : ℝ,
      (heat (t+h-r) (x-z) * heat r z / heat (t+h) x -
        heat (t-r) (x-z) * heat r z / heat t x)^2) ≤
      Real.sqrt Real.pi / 2 * Real.sqrt h +
        2 * (T / (δ * Real.sqrt Real.pi) * Real.sqrt h) +
        2 * (h * (Real.sqrt Real.pi * T^(3/2 : ℝ) / (8 * δ^3)) * x^2) := by
  have ht : 0 < t := lt_of_lt_of_le hδ hδt
  obtain ⟨hiA, hoA, hvA⟩ := integral_bridge_sq_over_initial_time_interval t h ht hh x
  obtain ⟨hiB, hoB, hvB⟩ := integral_bridge_sq t ht x
  -- prop:nogap, 2533: reuse lem:withgap at a horizon containing t+h.
  obtain ⟨hiC, hoC, hvC, _huC⟩ := GreensCDRP.integral_bridge_mul_bridge_time_bounds_Ioc
    δ t h T hδ1 hδ hδt (by linarith) hst hT x
  let A : ℝ → ℝ → ℝ := fun r z => heat (t+h-r) (x-z)^2 * heat r z^2 / heat (t+h) x^2
  let B : ℝ → ℝ → ℝ := fun r z => heat (t-r) (x-z)^2 * heat r z^2 / heat t x^2
  let C : ℝ → ℝ → ℝ := fun r z => heat (t+h-r) (x-z) * heat r z / heat (t+h) x *
    (heat (t-r) (x-z) * heat r z / heat t x)
  let F : ℝ → ℝ → ℝ := fun r z =>
    (heat (t+h-r) (x-z) * heat r z / heat (t+h) x -
      heat (t-r) (x-z) * heat r z / heat t x)^2
  have hpoint : ∀ r z, F r z = A r z + B r z - 2 * C r z := by
    intro r z
    dsimp [F, A, B, C]
    ring
  have hiF : ∀ r ∈ Set.Ioo 0 t, Integrable (F r) := by
    intro r hr
    have heq : F r = fun z => A r z + B r z - 2 * C r z := funext (hpoint r)
    rw [heq]
    exact ((hiA r hr).add (hiB r hr)).sub ((hiC r hr).const_mul 2)
  have hinner : ∀ r ∈ Set.Ioo 0 t,
      (∫ z, F r z) = (∫ z, A r z) + (∫ z, B r z) - 2 * ∫ z, C r z := by
    intro r hr
    simp_rw [hpoint]
    calc
      _ = (∫ z, (A r + B r) z) - ∫ z, 2 * C r z :=
        integral_sub ((hiA r hr).add (hiB r hr)) ((hiC r hr).const_mul 2)
      _ = _ := congrArg₂ (fun u v : ℝ => u - v)
        (integral_add (hiA r hr) (hiB r hr)) (integral_const_mul 2 (C r))
  have hoF : IntegrableOn (fun r => ∫ z, F r z) (Set.Ioo 0 t) := by
    apply (integrableOn_congr_fun hinner measurableSet_Ioo).mpr
    exact (hoA.add hoB).sub (hoC.const_mul 2)
  refine ⟨hiF, hoF, ?_⟩
  have heval : (∫ r in Set.Ioo 0 t, ∫ z, F r z) =
      (∫ r in Set.Ioo 0 t, ∫ z, A r z) +
        (∫ r in Set.Ioo 0 t, ∫ z, B r z) - 2 * ∫ r in Set.Ioo 0 t, ∫ z, C r z := by
    calc
      _ = ∫ r in Set.Ioo 0 t, ((∫ z, A r z) + (∫ z, B r z) - 2 * ∫ z, C r z) := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
        exact hinner r hr
      _ = (∫ r in Set.Ioo 0 t, ((fun r => ∫ z, A r z) + (fun r => ∫ z, B r z)) r) -
          ∫ r in Set.Ioo 0 t, 2 * ∫ z, C r z := integral_sub (hoA.add hoB) (hoC.const_mul 2)
      _ = _ := congrArg₂ (fun u v : ℝ => u - v)
        (integral_add hoA hoB) (integral_const_mul 2 (fun r => ∫ z, C r z))
  have hp : 0 < Real.sqrt Real.pi := Real.sqrt_pos.2 Real.pi_pos
  have hp2 := Real.sq_sqrt Real.pi_nonneg
  have hAlarge : (∫ r in Set.Ioo 0 t, ∫ z, A r z) ≤
      Real.sqrt (t+h) * Real.sqrt Real.pi / 2 := by
    rw [hvA]
    calc
      _ ≤ Real.sqrt (t+h) / (2 * Real.sqrt Real.pi) * Real.pi := by
        apply mul_le_mul_of_nonneg_left
        · linarith [Real.arcsin_le_pi_div_two (1-2*h/(t+h))]
        · positivity
      _ = _ := by field_simp [ne_of_gt hp]; nlinarith
  have hroots : Real.sqrt (t+h) - Real.sqrt t ≤ Real.sqrt h := by
    have ha := Real.sq_sqrt (show 0 ≤ t+h by linarith)
    have hb := Real.sq_sqrt ht.le
    have hc := Real.sq_sqrt hh.le
    nlinarith [Real.sqrt_nonneg (t+h), Real.sqrt_nonneg t, Real.sqrt_nonneg h,
      mul_nonneg (Real.sqrt_nonneg t) (Real.sqrt_nonneg h)]
  have hBvalue : (∫ r in Set.Ioo 0 t, ∫ z, B r z) =
      Real.sqrt t * Real.sqrt Real.pi / 2 := by rw [hvB, Real.sqrt_mul ht.le]
  have hCbase : Real.sqrt (Real.pi*t) / 2 = Real.sqrt t * Real.sqrt Real.pi / 2 := by
    rw [Real.sqrt_mul Real.pi_nonneg]
    ring
  rw [hCbase] at hvC
  -- prop:nogap, 2538: both errors are doubled by the coefficient −2.
  have hrootbound : (Real.sqrt (t+h)-Real.sqrt t) * Real.sqrt Real.pi / 2 ≤
      Real.sqrt Real.pi / 2 * Real.sqrt h := by
    have H := mul_le_mul_of_nonneg_right hroots (show 0 ≤ Real.sqrt Real.pi / 2 by positivity)
    nlinarith only [H]
  rw [heval, hBvalue]
  have hraw : (∫ r in Set.Ioo 0 t, ∫ z, A r z) + Real.sqrt t * Real.sqrt Real.pi / 2 -
      2 * (∫ r in Set.Ioo 0 t, ∫ z, C r z) ≤
      (Real.sqrt (t+h)-Real.sqrt t)*Real.sqrt Real.pi/2 +
      2 * (T / (δ * Real.sqrt Real.pi) * Real.sqrt h) +
      2 * (h * (Real.sqrt Real.pi * T^(3/2 : ℝ) / (8*δ^3)) * x^2) := by
    dsimp [A, C]
    linarith only [hAlarge, hvC]
  exact hraw.trans (by linarith only [hrootbound])

private lemma power_three_halves (u : ℝ) (hu : 0 < u) :
    u^(3/2 : ℝ) = u * Real.sqrt u := by
  rw [show (3/2 : ℝ) = 1 + 1/2 by norm_num, Real.rpow_add hu,
    Real.rpow_one, ← Real.sqrt_eq_rpow]

-- prop:nogap, 2538–2540: the corrected coefficient at horizon 2T is below 4.40.
private lemma increment_coefficient_lt :
    Real.sqrt Real.pi / 2 + 4 / Real.sqrt Real.pi +
      Real.sqrt Real.pi * Real.sqrt 2 / 2 < (22 / 5 : ℝ) := by
  have hp2 := Real.sq_sqrt Real.pi_nonneg
  have hplo : (1.7724 : ℝ) ≤ Real.sqrt Real.pi := by
    nlinarith only [hp2, Real.pi_gt_d4, Real.sqrt_nonneg Real.pi]
  have hphi : Real.sqrt Real.pi ≤ (1.7725 : ℝ) := by
    nlinarith only [hp2, Real.pi_lt_d4, Real.sqrt_nonneg Real.pi]
  have htwo : Real.sqrt 2 ≤ (1.4143 : ℝ) := by
    nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  have hdiv := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 4)
    (by norm_num : (0 : ℝ) < 1.7724) hplo
  have hprod := mul_le_mul hphi htwo (Real.sqrt_nonneg 2) (by norm_num : (0 : ℝ) ≤ 1.7725)
  norm_num at hdiv hprod
  linarith only [hphi, hdiv, hprod]

private lemma increment_coarse (δ t h x T K q : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hδt : δ ≤ t) (hh : h ∈ Set.Icc (0 : ℝ) 1) (hhpos : 0 < h)
    (ht : t ≤ T) (hT : 1 < T) (hx : x ∈ Set.Icc (-K) K) (hK : 1 < K)
    (hq : 0 ≤ q) (hroot : Real.sqrt h ≤ q) (hfirst : Real.sqrt h / δ ≤ q)
    (hsecond : h / δ^3 ≤ q) :
    (∀ r ∈ Set.Ioo 0 t, Integrable (fun z : ℝ =>
      (heat (t+h-r) (x-z) * heat r z / heat (t+h) x -
        heat (t-r) (x-z) * heat r z / heat t x)^2)) ∧
    IntegrableOn (fun r : ℝ => ∫ z : ℝ,
      (heat (t+h-r) (x-z) * heat r z / heat (t+h) x -
        heat (t-r) (x-z) * heat r z / heat t x)^2) (Set.Ioo 0 t) ∧
    (∫ r in Set.Ioo 0 t, ∫ z : ℝ,
      (heat (t+h-r) (x-z) * heat r z / heat (t+h) x -
        heat (t-r) (x-z) * heat r z / heat t x)^2) ≤
      10 * T^(3/2 : ℝ) * K^2 * q := by
  -- D9: t+h ≤ 2T and 2T > 1, including the case t+h ≤ 1.
  obtain ⟨hi, ho, hb⟩ := increment_gap δ t h x (2*T) hδ hδ1 hδt hhpos
    (by linarith) (by linarith [hh.2])
  refine ⟨hi, ho, ?_⟩
  have hTpos : 0 < T := by linarith
  have hTp : 1 ≤ T^(3/2 : ℝ) := Real.one_le_rpow hT.le (by norm_num)
  have hTpow : T ≤ T^(3/2 : ℝ) := by
    rw [power_three_halves T hTpos]
    have hs : 1 ≤ Real.sqrt T := by
      nlinarith only [Real.sq_sqrt hTpos.le, Real.sqrt_nonneg T, hT]
    exact le_mul_of_one_le_right hTpos.le hs
  have hK2 : 1 ≤ K^2 := by nlinarith only [hK, sq_nonneg (K-1)]
  have hx2 : x^2 ≤ K^2 := by nlinarith only [hx.1, hx.2]
  let P : ℝ := T^(3/2 : ℝ) * K^2
  have hP : 1 ≤ P := one_le_mul_of_one_le_of_one_le hTp hK2
  have hTP : T ≤ P := hTpow.trans (le_mul_of_one_le_right (by positivity) hK2)
  have hnormroot : Real.sqrt h ≤ P*q :=
    hroot.trans (le_mul_of_one_le_left hq hP)
  have hnormfirst : T * (Real.sqrt h / δ) ≤ P*q :=
    mul_le_mul hTP hfirst (by positivity) (by dsimp [P]; positivity)
  have hnormsecond : T^(3/2 : ℝ) * x^2 * (h/δ^3) ≤ P*q := by
    exact mul_le_mul
      (mul_le_mul_of_nonneg_left hx2 (by positivity)) hsecond
      (by positivity) (by dsimp [P]; positivity)
  have hpow : (2*T)^(3/2 : ℝ) = 2 * Real.sqrt 2 * T^(3/2 : ℝ) := by
    rw [power_three_halves (2*T) (by positivity), power_three_halves T hTpos,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  have hfirsteq : 2 * (2*T / (δ * Real.sqrt Real.pi) * Real.sqrt h) =
      (4 / Real.sqrt Real.pi) * (T * (Real.sqrt h / δ)) := by ring
  have hsecondeq : 2 * (h * (Real.sqrt Real.pi * (2*T)^(3/2 : ℝ) /
      (8 * δ^3)) * x^2) =
      (Real.sqrt Real.pi * Real.sqrt 2 / 2) *
        (T^(3/2 : ℝ) * x^2 * (h/δ^3)) := by rw [hpow]; ring
  rw [hfirsteq, hsecondeq] at hb
  have h1 := mul_le_mul_of_nonneg_left hnormroot
    (show 0 ≤ Real.sqrt Real.pi / 2 by positivity)
  have h2 := mul_le_mul_of_nonneg_left hnormfirst
    (show 0 ≤ 4 / Real.sqrt Real.pi by positivity)
  have h3 := mul_le_mul_of_nonneg_left hnormsecond
    (show 0 ≤ Real.sqrt Real.pi * Real.sqrt 2 / 2 by positivity)
  have hc : Real.sqrt Real.pi / 2 + 4 / Real.sqrt Real.pi +
      Real.sqrt Real.pi * Real.sqrt 2 / 2 ≤ 10 := by linarith only [increment_coefficient_lt]
  calc
    _ ≤ (Real.sqrt Real.pi / 2 + 4 / Real.sqrt Real.pi +
        Real.sqrt Real.pi * Real.sqrt 2 / 2) * (P*q) := by
      linarith only [hb, h1, h2, h3]
    _ ≤ 10 * (P*q) := mul_le_mul_of_nonneg_right hc (by dsimp [P]; positivity)
    _ = _ := by dsimp [P]; ring

/-- The CDRP time-increment bounds of prop:nogap, including δ = 1 in part (ii).
The proof uses lem:near0 and the squared bridge expansion with lem:withgap at 2T. -/
theorem integral_bridge_time_increment_sq_le_Ioc :
    ∀ T K : ℝ, 1 < T → 1 < K →
      ∀ t ∈ Set.Icc 0 T, ∀ x ∈ Set.Icc (-K) K, ∀ h ∈ Set.Icc (0 : ℝ) 1,
      (∀ r ∈ Set.Ioo 0 t,
        Integrable (fun z : ℝ =>
          (heat (t + h - r) (x - z) * heat r z / heat (t + h) x -
            heat (t - r) (x - z) * heat r z / heat t x) ^ 2)) ∧
      IntegrableOn
        (fun r : ℝ => ∫ z : ℝ,
          (heat (t + h - r) (x - z) * heat r z / heat (t + h) x -
            heat (t - r) (x - z) * heat r z / heat t x) ^ 2)
        (Set.Ioo 0 t) ∧
      (∫ r in Set.Ioo 0 t, ∫ z : ℝ,
          (heat (t + h - r) (x - z) * heat r z / heat (t + h) x -
            heat (t - r) (x - z) * heat r z / heat t x) ^ 2) ≤
        10 * T ^ (3 / 2 : ℝ) * K ^ 2 * h ^ (1 / 7 : ℝ) ∧
      ∀ δ ∈ Set.Ioc (0 : ℝ) 1, t ∈ Set.Icc δ T → t + h ∈ Set.Icc δ T →
        (∫ r in Set.Ioo 0 t, ∫ z : ℝ,
            (heat (t + h - r) (x - z) * heat r z / heat (t + h) x -
              heat (t - r) (x - z) * heat r z / heat t x) ^ 2) ≤
          10 / δ ^ 3 * T ^ (3 / 2 : ℝ) * K ^ 2 * Real.sqrt h := by
  intro T K hT hK t ht x hx h hh
  have hK2 : 1 ≤ K^2 := by nlinarith only [hK, sq_nonneg (K-1)]
  have hTp : 1 ≤ T^(3/2 : ℝ) := Real.one_le_rpow hT.le (by norm_num)
  have hfactor : 1 ≤ T^(3/2 : ℝ) * K^2 := one_le_mul_of_one_le_of_one_le hTp hK2
  -- prop:nogap, 2532: the zero increment vanishes identically.
  by_cases hh0 : h = 0
  · subst h
    simp only [add_zero, sub_self, zero_pow (by decide : 2 ≠ 0),
      integral_zero, integrableOn_zero, Real.sqrt_zero, mul_zero,
      Real.zero_rpow (by norm_num : (1/7 : ℝ) ≠ 0), le_refl, and_self,
      implies_true]
    exact ⟨fun _r _hr => integrable_zero _ _ _, trivial⟩
  have hhpos : 0 < h := lt_of_le_of_ne hh.1 (Ne.symm hh0)
  have hq : 0 < h^(2/7 : ℝ) := Real.rpow_pos_of_pos hhpos _
  have hq1 : h^(2/7 : ℝ) ≤ 1 := Real.rpow_le_one hh.1 hh.2 (by norm_num)
  have hsmall : Real.sqrt h ≤ h^(1/7 : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_ge' hh.1 hh.2 (by norm_num) (by norm_num)
  have hfirst : Real.sqrt h / h^(2/7 : ℝ) ≤ h^(1/7 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hhpos]
    exact Real.rpow_le_rpow_of_exponent_ge' hh.1 hh.2 (by norm_num) (by norm_num)
  have hdiv : h / (h^(2/7 : ℝ))^3 = h^(1/7 : ℝ) := by
    calc
      _ = h^((1 : ℝ)) / h^((2/7 : ℝ)*3) := by
        rw [Real.rpow_one, Real.rpow_mul hh.1, Real.rpow_ofNat]
      _ = h^((1 : ℝ)-(2/7 : ℝ)*3) := (Real.rpow_sub hhpos _ _).symm
      _ = _ := by norm_num
  have hi :
      (∀ r ∈ Set.Ioo 0 t, Integrable (fun z : ℝ =>
        (heat (t+h-r) (x-z) * heat r z / heat (t+h) x -
          heat (t-r) (x-z) * heat r z / heat t x)^2)) ∧
      IntegrableOn (fun r : ℝ => ∫ z : ℝ,
        (heat (t+h-r) (x-z) * heat r z / heat (t+h) x -
          heat (t-r) (x-z) * heat r z / heat t x)^2) (Set.Ioo 0 t) ∧
      (∫ r in Set.Ioo 0 t, ∫ z : ℝ,
        (heat (t+h-r) (x-z) * heat r z / heat (t+h) x -
          heat (t-r) (x-z) * heat r z / heat t x)^2) ≤
        10*T^(3/2 : ℝ)*K^2*h^(1/7 : ℝ) := by
    -- prop:nogap, 2532–2533: split at t = h^(2/7).
    by_cases hts : t ≤ h^(2/7 : ℝ)
    · obtain ⟨hi, ho, hb⟩ := integral_bridge_time_increment_sq_le_near_zero
        h hh (2/7) (by constructor <;> norm_num) t ⟨ht.1, hts⟩ x
      refine ⟨hi, ho, hb.trans ?_⟩
      norm_num at hb ⊢
      have H := mul_le_mul_of_nonneg_right hfactor (Real.rpow_nonneg hh.1 (1/7 : ℝ))
      nlinarith only [H]
    · exact increment_coarse (h^(2/7 : ℝ)) t h x T K (h^(1/7 : ℝ)) hq hq1
        (not_le.mp hts).le hh hhpos ht.2 hT hx hK (by positivity) hsmall hfirst hdiv.le
  refine ⟨hi.1, hi.2.1, hi.2.2, ?_⟩
  -- prop:nogap, 2543–2548: the same expansion at a fixed positive lower gap.
  intro δ hδ htδ _hst
  have hd3 : 0 < δ^3 := pow_pos hδ.1 3
  have hdle : δ^3 ≤ 1 := pow_le_one₀ hδ.1.le hδ.2
  have hdcube : δ^3 ≤ δ := by
    have H := mul_nonneg (mul_nonneg hδ.1.le (sub_nonneg.mpr hδ.2))
      (show 0 ≤ δ+1 by linarith only [hδ.1])
    nlinarith only [H]
  have hhroot : h ≤ Real.sqrt h := by
    nlinarith only [Real.sq_sqrt hh.1, Real.sqrt_nonneg h, hh.2]
  obtain ⟨_hi, _ho, hb⟩ := increment_coarse δ t h x T K (Real.sqrt h / δ^3)
    hδ.1 hδ.2 htδ.1 hh hhpos ht.2 hT hx hK (by positivity)
    (le_div_self (Real.sqrt_nonneg h) hd3 hdle)
    (div_le_div_of_nonneg_left (Real.sqrt_nonneg h) hd3 hdcube)
    (div_le_div_of_nonneg_right hhroot hd3.le)
  convert hb using 1
  ring

/-- The frozen CDRP prop:nogap estimate, obtained by restricting the unit-gap
version to 0 < δ < 1. -/
theorem integral_bridge_time_increment_sq_le_min_gap_lt_one :
    ∀ T K : ℝ, 1 < T → 1 < K →
      ∀ t ∈ Set.Icc 0 T, ∀ x ∈ Set.Icc (-K) K, ∀ h ∈ Set.Icc (0 : ℝ) 1,
      (∀ r ∈ Set.Ioo 0 t,
        Integrable (fun z : ℝ =>
          (heat (t + h - r) (x - z) * heat r z / heat (t + h) x -
            heat (t - r) (x - z) * heat r z / heat t x) ^ 2)) ∧
      IntegrableOn
        (fun r : ℝ => ∫ z : ℝ,
          (heat (t + h - r) (x - z) * heat r z / heat (t + h) x -
            heat (t - r) (x - z) * heat r z / heat t x) ^ 2)
        (Set.Ioo 0 t) ∧
      (∫ r in Set.Ioo 0 t, ∫ z : ℝ,
          (heat (t + h - r) (x - z) * heat r z / heat (t + h) x -
            heat (t - r) (x - z) * heat r z / heat t x) ^ 2) ≤
        10 * T ^ (3 / 2 : ℝ) * K ^ 2 * h ^ (1 / 7 : ℝ) ∧
      ∀ δ ∈ Set.Ioo (0 : ℝ) 1, t ∈ Set.Icc δ T → t + h ∈ Set.Icc δ T →
        (∫ r in Set.Ioo 0 t, ∫ z : ℝ,
            (heat (t + h - r) (x - z) * heat r z / heat (t + h) x -
              heat (t - r) (x - z) * heat r z / heat t x) ^ 2) ≤
          10 / δ ^ 3 * T ^ (3 / 2 : ℝ) * K ^ 2 * Real.sqrt h := by
  intro T K hT hK t ht x hx h hh
  obtain ⟨hi, ho, hb, hgap⟩ := integral_bridge_time_increment_sq_le_Ioc T K hT hK t ht x hx h hh
  exact ⟨hi, ho, hb, fun δ hδ => hgap δ ⟨hδ.1, hδ.2.le⟩⟩

end GreensCDRP.Provider

end
