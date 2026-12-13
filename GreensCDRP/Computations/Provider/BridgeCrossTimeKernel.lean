module

public import GreensCDRP.Frozen.Assumptions.HeatKernel
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import GreensCDRP.GaussianAdapters.HeatKernel
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Tactic

/-!
# Provider for `lem:diffhspace`
-/

@[expose] public section

namespace GreensCDRP.Provider

open MeasureTheory

private noncomputable def bridgeD (t h r : ℝ)
    (_ht : 0 < t) (_hh : 0 < h) (_hr : 0 < r) (_hrt : r < t) : ℝ :=
  (t + h) * (t - r) + t * (t + h - r)

private noncomputable def bridgeA (t h r : ℝ)
    (_ht : 0 < t) (_hh : 0 < h) (_hr : 0 < r) (_hrt : r < t) : ℝ :=
  bridgeD t h r _ht _hh _hr _hrt / (2 * (t + h - r) * (t - r) * r)

private noncomputable def bridgeCenter (t h x r : ℝ)
    (_ht : 0 < t) (_hh : 0 < h) (_hr : 0 < r) (_hrt : r < t) : ℝ :=
  (2 * t + h - 2 * r) * r * x / bridgeD t h r _ht _hh _hr _hrt

private noncomputable def bridgeTail (t h r : ℝ)
    (_ht : 0 < t) (_hh : 0 < h) (_hr : 0 < r) (_hrt : r < t) : ℝ :=
  -(h ^ 2 * r / (2 * t * (t + h) * bridgeD t h r _ht _hh _hr _hrt))

private noncomputable def bridgeK (t h r : ℝ)
    (_ht : 0 < t) (_hh : 0 < h) (_hr : 0 < r) (_hrt : r < t) : ℝ :=
  (((Real.sqrt (2 * Real.pi * (t + h - r)))⁻¹ *
        (Real.sqrt (2 * Real.pi * r))⁻¹) /
      (Real.sqrt (2 * Real.pi * (t + h)))⁻¹) *
    (((Real.sqrt (2 * Real.pi * (t - r)))⁻¹ *
        (Real.sqrt (2 * Real.pi * r))⁻¹) /
      (Real.sqrt (2 * Real.pi * t))⁻¹)

private lemma bridge_exponent_identity (t h x r z : ℝ)
    (ht : 0 < t) (hh : 0 < h) (hr : 0 < r) (hrt : r < t) :
    -((x - z) ^ 2 / (2 * (t + h - r))) - ((z ^ 2) / (2 * r)) +
        x ^ 2 / (2 * (t + h)) - ((x - z) ^ 2 / (2 * (t - r))) -
        ((z ^ 2) / (2 * r)) + x ^ 2 / (2 * t) =
      bridgeTail t h r ht hh hr hrt * x ^ 2 +
        (-bridgeA t h r ht hh hr hrt) * (z - bridgeCenter t h x r ht hh hr hrt) ^ 2 := by
  have hP : 0 < t - r := sub_pos.mpr hrt
  have hQ : 0 < t + h - r := by linarith
  have hTH : 0 < t + h := by linarith
  have hD : 0 < bridgeD t h r ht hh hr hrt := by
    dsimp [bridgeD]
    positivity
  have ht0 := ne_of_gt ht
  have hh0 := ne_of_gt hh
  have hr0 := ne_of_gt hr
  have hP0 := ne_of_gt hP
  have hQ0 := ne_of_gt hQ
  have hTH0 := ne_of_gt hTH
  have hD0 := ne_of_gt hD
  dsimp [bridgeTail, bridgeA, bridgeCenter, bridgeD]
  field_simp [ht0, hh0, hr0, hP0, hQ0, hTH0, hD0]
  ring

private lemma bridge_exp_ratio (t h x r z : ℝ)
    (ht : 0 < t) (hh : 0 < h) (hr : 0 < r) (hrt : r < t) :
    (Real.exp (-((x - z) ^ 2) / (2 * (t + h - r))) *
        Real.exp (-(z ^ 2) / (2 * r)) /
          Real.exp (-(x ^ 2) / (2 * (t + h)))) *
      (Real.exp (-((x - z) ^ 2) / (2 * (t - r))) *
        Real.exp (-(z ^ 2) / (2 * r)) /
          Real.exp (-(x ^ 2) / (2 * t))) =
    Real.exp (bridgeTail t h r ht hh hr hrt * x ^ 2) *
      Real.exp (-bridgeA t h r ht hh hr hrt * (z - bridgeCenter t h x r ht hh hr hrt) ^ 2) := by
  have hpoly := bridge_exponent_identity t h x r z ht hh hr hrt
  calc
    _ = Real.exp
        (-(x - z) ^ 2 / (2 * (t + h - r)) +
          (-(z ^ 2) / (2 * r)) +
          -(-(x ^ 2) / (2 * (t + h))) +
          (-(x - z) ^ 2 / (2 * (t - r))) +
          (-(z ^ 2) / (2 * r)) +
          -(-(x ^ 2) / (2 * t))) := by
      simp only [div_eq_mul_inv, ← Real.exp_neg]
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    _ = _ := by
      simp only [neg_div, neg_neg]
      rw [← Real.exp_add]
      congr 1

private lemma bridge_product_gaussian (t h x r z : ℝ)
    (ht : 0 < t) (hh : 0 < h) (hr : 0 < r) (hrt : r < t) :
    heat (t + h - r) (x - z) * heat r z / heat (t + h) x *
        (heat (t - r) (x - z) * heat r z / heat t x) =
      bridgeK t h r ht hh hr hrt * Real.exp (bridgeTail t h r ht hh hr hrt * x ^ 2) *
        Real.exp (-bridgeA t h r ht hh hr hrt * (z - bridgeCenter t h x r ht hh hr hrt) ^ 2) := by
  have hP : 0 < t - r := sub_pos.mpr hrt
  have hQ : 0 < t + h - r := by linarith
  have hTH : 0 < t + h := by linarith
  rw [HeatKernel.heat_eq_of_pos hQ, HeatKernel.heat_eq_of_pos hr, HeatKernel.heat_eq_of_pos hTH,
    HeatKernel.heat_eq_of_pos hP, HeatKernel.heat_eq_of_pos ht]
  let aq := Real.sqrt (2 * Real.pi * (t + h - r))
  let ar := Real.sqrt (2 * Real.pi * r)
  let ath := Real.sqrt (2 * Real.pi * (t + h))
  let ap := Real.sqrt (2 * Real.pi * (t - r))
  let aT := Real.sqrt (2 * Real.pi * t)
  let eq := Real.exp (-((x - z) ^ 2) / (2 * (t + h - r)))
  let er := Real.exp (-(z ^ 2) / (2 * r))
  let eth := Real.exp (-(x ^ 2) / (2 * (t + h)))
  let ep := Real.exp (-((x - z) ^ 2) / (2 * (t - r)))
  let et := Real.exp (-(x ^ 2) / (2 * t))
  have hcoef :
      (((aq⁻¹ * eq) * (ar⁻¹ * er) / (ath⁻¹ * eth)) *
        ((ap⁻¹ * ep) * (ar⁻¹ * er) / (aT⁻¹ * et))) =
      bridgeK t h r ht hh hr hrt *
        ((eq * er / eth) * (ep * er / et)) := by
    dsimp [bridgeK, aq, ar, ath, ap, aT, eq, er, eth, ep, et]
    simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
    ring
  rw [hcoef, bridge_exp_ratio t h x r z ht hh hr hrt]
  ring

private lemma bridge_constant_identity (t h r : ℝ)
    (ht : 0 < t) (hh : 0 < h) (hr : 0 < r) (hrt : r < t) :
    bridgeK t h r ht hh hr hrt * Real.sqrt (Real.pi / bridgeA t h r ht hh hr hrt) =
      Real.sqrt (t * (t + h)) /
        Real.sqrt (2 * Real.pi * r * bridgeD t h r ht hh hr hrt) := by
  have hP : 0 < t - r := sub_pos.mpr hrt
  have hQ : 0 < t + h - r := by linarith
  have hTH : 0 < t + h := by linarith
  have hD : 0 < bridgeD t h r ht hh hr hrt := by
    dsimp [bridgeD]
    positivity
  have hA : 0 < bridgeA t h r ht hh hr hrt := by
    dsimp [bridgeA]
    positivity
  have hK : 0 < bridgeK t h r ht hh hr hrt := by
    dsimp [bridgeK]
    positivity
  apply (sq_eq_sq₀
    (by exact (mul_pos hK (Real.sqrt_pos.2 (div_pos Real.pi_pos hA))).le)
    (by positivity : 0 ≤ Real.sqrt (t * (t + h)) /
      Real.sqrt (2 * Real.pi * r * bridgeD t h r ht hh hr hrt))).1
  have hq2 : Real.sqrt (2 * Real.pi * (t + h - r)) ^ 2 =
      2 * Real.pi * (t + h - r) := Real.sq_sqrt (by positivity)
  have hr2 : Real.sqrt (2 * Real.pi * r) ^ 2 =
      2 * Real.pi * r := Real.sq_sqrt (by positivity)
  have hth2 : Real.sqrt (2 * Real.pi * (t + h)) ^ 2 =
      2 * Real.pi * (t + h) := Real.sq_sqrt (by positivity)
  have hp2 : Real.sqrt (2 * Real.pi * (t - r)) ^ 2 =
      2 * Real.pi * (t - r) := Real.sq_sqrt (by positivity)
  have ht2 : Real.sqrt (2 * Real.pi * t) ^ 2 = 2 * Real.pi * t :=
    Real.sq_sqrt (by positivity)
  have hpiA : Real.sqrt (Real.pi / bridgeA t h r ht hh hr hrt) ^ 2 =
      Real.pi / bridgeA t h r ht hh hr hrt := Real.sq_sqrt (by positivity)
  have hnum : Real.sqrt (t * (t + h)) ^ 2 = t * (t + h) :=
    Real.sq_sqrt (by positivity)
  have hden : Real.sqrt (2 * Real.pi * r * bridgeD t h r ht hh hr hrt) ^ 2 =
      2 * Real.pi * r * bridgeD t h r ht hh hr hrt := Real.sq_sqrt (by positivity)
  simp only [mul_pow, div_pow, hpiA, hnum, hden]
  dsimp [bridgeK, bridgeA, bridgeD]
  simp only [mul_pow, div_pow, inv_pow, hq2, hr2, hth2, hp2, ht2]
  field_simp [ne_of_gt ht, ne_of_gt hh, ne_of_gt hr, ne_of_gt hP,
    ne_of_gt hQ, ne_of_gt hTH, ne_of_gt hD]

private lemma bridge_gaussian_integrable (t h x r : ℝ)
    (ht : 0 < t) (hh : 0 < h) (hr : 0 < r) (hrt : r < t) :
    Integrable (fun z : ℝ => Real.exp (-bridgeA t h r ht hh hr hrt *
      (z - bridgeCenter t h x r ht hh hr hrt) ^ 2)) volume := by
  have hP : 0 < t - r := sub_pos.mpr hrt
  have hQ : 0 < t + h - r := by linarith
  have hD : 0 < bridgeD t h r ht hh hr hrt := by
    dsimp [bridgeD]
    positivity
  have hA : 0 < bridgeA t h r ht hh hr hrt := by
    dsimp [bridgeA]
    positivity
  have hcomp := (MeasureTheory.measurePreserving_add_right volume
    (-(bridgeCenter t h x r ht hh hr hrt))).integrable_comp
      (g := fun y : ℝ => Real.exp (-bridgeA t h r ht hh hr hrt * y ^ 2)) (by fun_prop)
  have htranslated :
      Integrable ((fun y : ℝ => Real.exp (-bridgeA t h r ht hh hr hrt * y ^ 2)) ∘
        (fun z : ℝ => z + -(bridgeCenter t h x r ht hh hr hrt))) volume :=
    hcomp.mpr (integrable_exp_neg_mul_sq hA)
  simpa [Function.comp_def, sub_eq_add_neg] using htranslated

private lemma bridge_gaussian_integral (t h x r : ℝ)
    (ht : 0 < t) (hh : 0 < h) (hr : 0 < r) (hrt : r < t) :
    (∫ z : ℝ, Real.exp (-bridgeA t h r ht hh hr hrt *
      (z - bridgeCenter t h x r ht hh hr hrt) ^ 2)) =
      Real.sqrt (Real.pi / bridgeA t h r ht hh hr hrt) := by
  rw [MeasureTheory.integral_sub_right_eq_self
    (fun z : ℝ => Real.exp (-bridgeA t h r ht hh hr hrt * z ^ 2))
    (bridgeCenter t h x r ht hh hr hrt)]
  rw [integral_gaussian]

/-- Completing the square and integrating the spatial Gaussian in `lem:diffhspace`,
including integrability and the support indicator. -/
theorem integral_bridge_mul_bridge_at_two_end_times :
    ∀ t : ℝ, 0 < t → ∀ h : ℝ, 0 < h → ∀ x r : ℝ,
      Integrable (fun z : ℝ =>
        heat (t + h - r) (x - z) * heat r z / heat (t + h) x *
          (heat (t - r) (x - z) * heat r z / heat t x)) ∧
      (∫ z : ℝ,
          heat (t + h - r) (x - z) * heat r z / heat (t + h) x *
            (heat (t - r) (x - z) * heat r z / heat t x)) =
        Real.sqrt (t * (t + h)) /
            Real.sqrt (2 * Real.pi * r * ((t + h) * (t - r) + t * (t + h - r))) *
          Real.exp (-(x ^ 2 / (2 * t) *
            (h ^ 2 * r / ((t + h) * ((t + h) * (t - r) + t * (t + h - r)))))) *
          Set.indicator (Set.Ioo 0 t) (fun _ => 1) r := by
  intro t ht h hh x r
  by_cases hr : 0 < r
  · by_cases hrt : r < t
    · -- lem:diffhspace: complete the square on the interior support.
      have hP : 0 < t - r := sub_pos.mpr hrt
      have hQ : 0 < t + h - r := by linarith
      have hTH : 0 < t + h := by linarith
      have hD : 0 < bridgeD t h r ht hh hr hrt := by
        dsimp [bridgeD]
        positivity
      have hri : r ∈ Set.Ioo 0 t := ⟨hr, hrt⟩
      have hfun :
          (fun z : ℝ =>
            heat (t + h - r) (x - z) * heat r z / heat (t + h) x *
              (heat (t - r) (x - z) * heat r z / heat t x)) =
            (fun z : ℝ => bridgeK t h r ht hh hr hrt *
              Real.exp (bridgeTail t h r ht hh hr hrt * x ^ 2) *
                Real.exp (-bridgeA t h r ht hh hr hrt * (z - bridgeCenter t h x r ht hh hr hrt) ^ 2)) := by
        funext z
        exact bridge_product_gaussian t h x r z ht hh hr hrt
      -- Integrate the translated Gaussian, then simplify its coefficient and exponent.
      have hgauss := bridge_gaussian_integrable t h x r ht hh hr hrt
      constructor
      · rw [hfun]
        exact hgauss.const_mul (bridgeK t h r ht hh hr hrt *
          Real.exp (bridgeTail t h r ht hh hr hrt * x ^ 2))
      · rw [Set.indicator_of_mem hri, mul_one, hfun,
          MeasureTheory.integral_const_mul,
          bridge_gaussian_integral t h x r ht hh hr hrt]
        calc
          (bridgeK t h r ht hh hr hrt * Real.exp (bridgeTail t h r ht hh hr hrt * x ^ 2)) *
              Real.sqrt (Real.pi / bridgeA t h r ht hh hr hrt) =
            (bridgeK t h r ht hh hr hrt * Real.sqrt (Real.pi / bridgeA t h r ht hh hr hrt)) *
              Real.exp (bridgeTail t h r ht hh hr hrt * x ^ 2) := by ring
          _ = Real.sqrt (t * (t + h)) /
                Real.sqrt (2 * Real.pi * r * bridgeD t h r ht hh hr hrt) *
              Real.exp (bridgeTail t h r ht hh hr hrt * x ^ 2) := by
            rw [bridge_constant_identity t h r ht hh hr hrt]
          _ = Real.sqrt (t * (t + h)) /
                Real.sqrt (2 * Real.pi * r *
                  ((t + h) * (t - r) + t * (t + h - r))) *
              Real.exp (-(x ^ 2 / (2 * t) *
                (h ^ 2 * r / ((t + h) *
                  ((t + h) * (t - r) + t * (t + h - r)))))) := by
            congr 1
            congr 1
            dsimp [bridgeTail, bridgeD]
            field_simp [ne_of_gt ht, ne_of_gt hh, ne_of_gt hr,
              ne_of_gt hP, ne_of_gt hQ, ne_of_gt hTH, ne_of_gt hD]
    · -- Outside the support the heat factor vanishes.
      have htr : ¬ 0 < t - r := by linarith
      have hzero :
          (fun z : ℝ =>
            heat (t + h - r) (x - z) * heat r z / heat (t + h) x *
              (heat (t - r) (x - z) * heat r z / heat t x)) =
            fun _ => 0 := by
        funext z
        rw [HeatKernel.heat_eq_zero_of_nonpos (le_of_not_gt htr)]
        ring
      constructor
      · rw [hzero]
        exact integrable_zero ℝ ℝ volume
      · rw [hzero]
        simp [Set.indicator, hrt]
  · have hzero :
        (fun z : ℝ =>
          heat (t + h - r) (x - z) * heat r z / heat (t + h) x *
            (heat (t - r) (x - z) * heat r z / heat t x)) =
          fun _ => 0 := by
      funext z
      rw [HeatKernel.heat_eq_zero_of_nonpos (le_of_not_gt hr)]
      ring
    constructor
    · rw [hzero]
      exact integrable_zero ℝ ℝ volume
    · rw [hzero]
      simp [Set.indicator, hr]

end GreensCDRP.Provider

end
