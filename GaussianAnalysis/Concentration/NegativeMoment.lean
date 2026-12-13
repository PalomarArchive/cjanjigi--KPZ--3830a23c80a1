module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-!
# Negative moments from a Gaussian lower tail

If `P(X < a e^{-bz}) ≤ e^{-z²/2}` for every `z > 0`, then `X > 0` almost surely, and for every
`q > 0` the negative moment `E[X^{-q}]` is finite, with the explicit bound
`a^{-q} (1 + q b √(2π) e^{(qb)²/2})`, both as a lower integral and as a real integral with its
integrability. Positivity is proved first, from the tail alone.

Origin: Run 063 (M1), Run 085 (pos_M1), Run 087 (moved to `GaussianAnalysis`; calibration by the
intake audit).
-/

open MeasureTheory
open scoped ENNReal

public section

namespace GaussianAnalysis

universe u

open Filter Set in
/-- The Gaussian integral `∫ θ exp(θ t - t²/2) dt = θ √(2π) exp(θ²/2)`, with integrability. -/
private lemma integrable_and_integral_exp_linear_sub_sq (θ : ℝ) :
    Integrable (fun t : ℝ => θ * Real.exp (θ * t - t ^ 2 / 2)) ∧
      ∫ t : ℝ, θ * Real.exp (θ * t - t ^ 2 / 2) =
        θ * (Real.sqrt (2 * Real.pi) * Real.exp (θ ^ 2 / 2)) := by
  have hfun : (fun t : ℝ => θ * Real.exp (θ * t - t ^ 2 / 2)) =
      fun t => (θ * Real.exp (θ ^ 2 / 2)) * Real.exp (-(1 / 2 : ℝ) * (t - θ) ^ 2) := by
    funext t
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have hint : Integrable (fun t : ℝ => Real.exp (-(1 / 2 : ℝ) * (t - θ) ^ 2)) :=
    (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).comp_sub_right θ
  rw [hfun]
  refine ⟨hint.const_mul _, ?_⟩
  rw [integral_const_mul, integral_sub_right_eq_self
    (fun t : ℝ => Real.exp (-(1 / 2 : ℝ) * t ^ 2)) θ, integral_gaussian]
  have : Real.pi / (1 / 2) = 2 * Real.pi := by ring
  rw [this]
  ring

open Filter Set Topology in
/-- A Gaussian lower tail proves positivity before negative powers are integrated. -/
theorem ae_pos_and_negative_moment_of_lower_tail :
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X : Ω → ℝ) (a b : ℝ),
    Measurable X → 0 < a → 0 < b →
    (∀ z : ℝ, 0 < z → P {ω | X ω < a * Real.exp (-b * z)} ≤
      ENNReal.ofReal (Real.exp (-(z ^ 2) / 2))) →
    (∀ᵐ ω ∂P, 0 < X ω) ∧
      ∀ q : ℝ, 0 < q →
      let C := a ^ (-q) *
        (1 + q * b * Real.sqrt (2 * Real.pi) * Real.exp ((q * b) ^ 2 / 2))
      0 < C ∧
        (∫⁻ ω, (if X ω ≤ 0 then ∞ else ENNReal.ofReal (X ω) ^ (-q)) ∂P) ≤
          ENNReal.ofReal C ∧
        (∫⁻ ω, ENNReal.ofReal (X ω) ^ (-q) ∂P) ≤ ENNReal.ofReal C ∧
        Integrable (fun ω => X ω ^ (-q)) P ∧
        (∫ ω, X ω ^ (-q) ∂P) ≤ C := by
  intro Ω _ P _ X a b hX ha hb htail
  -- positivity first: `{X ≤ 0}` lies in every lower-tail event
  have hnull : P {ω | X ω ≤ 0} = 0 := by
    refine le_antisymm ?_ zero_le
    have hle : ∀ z : ℝ, 0 < z →
        P {ω | X ω ≤ 0} ≤ ENNReal.ofReal (Real.exp (-(z ^ 2) / 2)) := fun z hz =>
      (measure_mono fun ω (hω : X ω ≤ 0) =>
        (lt_of_le_of_lt hω (mul_pos ha (Real.exp_pos _)) :
          X ω < a * Real.exp (-b * z))).trans (htail z hz)
    have h1 : Tendsto (fun z : ℝ => z ^ 2 / 2) atTop atTop :=
      (tendsto_pow_atTop two_ne_zero).atTop_div_const two_pos
    have h2 : Tendsto (fun z : ℝ => Real.exp (-(z ^ 2) / 2)) atTop (𝓝 0) := by
      have := Real.tendsto_exp_neg_atTop_nhds_zero.comp h1
      refine this.congr fun z => ?_
      simp [neg_div]
    have h3 : Tendsto (fun z : ℝ => ENNReal.ofReal (Real.exp (-(z ^ 2) / 2))) atTop (𝓝 0) := by
      simpa using ENNReal.tendsto_ofReal h2
    exact ge_of_tendsto h3 (eventually_gt_atTop 0 |>.mono fun z hz => hle z hz)
  have hpos : ∀ᵐ ω ∂P, 0 < X ω := by
    rw [ae_iff]
    simpa only [not_lt] using hnull
  refine ⟨hpos, fun q hq => ?_⟩
  intro C
  set θ := q * b with hθdef
  have hθ : 0 < θ := mul_pos hq hb
  have hC : 0 < C := by positivity
  -- the positive part of the shifted logarithm
  set Y : Ω → ℝ := fun ω => max (Real.log (a / X ω) / b) 0 with hYdef
  have hYm : Measurable Y :=
    ((Real.measurable_log.comp (measurable_const.div hX)).div_const b).max measurable_const
  have hY0 : ∀ ω, 0 ≤ Y ω := fun ω => le_max_right _ _
  -- pointwise bound on the positive event
  have hpt : ∀ ω, 0 < X ω → X ω ^ (-q) ≤ a ^ (-q) * Real.exp (θ * Y ω) := by
    intro ω hXω
    have heq : X ω ^ (-q) = a ^ (-q) * Real.exp (θ * (Real.log (a / X ω) / b)) := by
      rw [Real.rpow_def_of_pos hXω, Real.rpow_def_of_pos ha, ← Real.exp_add,
        Real.log_div ha.ne' hXω.ne', hθdef]
      congr 1
      field_simp
      ring
    rw [heq]
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_max_left _ _) hθ.le))
      (Real.rpow_nonneg ha.le _)
  -- the tail of `Y`
  have htailY : ∀ t : ℝ, 0 < t →
      P {ω | t < Y ω} ≤ ENNReal.ofReal (Real.exp (-(t ^ 2) / 2)) := by
    intro t ht
    have hsub : {ω | t < Y ω} ⊆ {ω | X ω < a * Real.exp (-b * t)} ∪ {ω | X ω ≤ 0} := by
      intro ω hω
      by_cases hXω : X ω ≤ 0
      · exact Or.inr hXω
      · left
        replace hXω := not_le.mp hXω
        have hω' : t < Real.log (a / X ω) / b := by
          rcases lt_max_iff.mp (show t < max (Real.log (a / X ω) / b) 0 from hω) with h | h
          · exact h
          · exact absurd h (not_lt.mpr ht.le)
        have h1 : b * t < Real.log (a / X ω) := by
          rw [lt_div_iff₀ hb] at hω'; linarith
        rw [Real.lt_log_iff_exp_lt (div_pos ha hXω)] at h1
        show X ω < a * Real.exp (-b * t)
        rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, lt_div_iff₀ (Real.exp_pos _)]
        rw [lt_div_iff₀ hXω] at h1
        linarith
    calc P {ω | t < Y ω}
        ≤ P ({ω | X ω < a * Real.exp (-b * t)} ∪ {ω | X ω ≤ 0}) := measure_mono hsub
      _ ≤ P {ω | X ω < a * Real.exp (-b * t)} + P {ω | X ω ≤ 0} := measure_union_le _ _
      _ = P {ω | X ω < a * Real.exp (-b * t)} := by rw [hnull, add_zero]
      _ ≤ _ := htail t ht
  -- layer cake for `exp(θ Y) - 1`
  have hderiv : ∀ y : ℝ, ∫ t in (0 : ℝ)..y, Real.exp (θ * t) * θ = Real.exp (θ * y) - 1 := by
    intro y
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t => Real.exp (θ * t)) (f' := fun t => Real.exp (θ * t) * θ) (a := 0) (b := y)
      (fun t _ => by
        have := ((hasDerivAt_id t).const_mul θ).exp
        simpa using this)
      ((by fun_prop : Continuous (fun t : ℝ => Real.exp (θ * t) * θ)).intervalIntegrable 0 y)
    simpa using this
  have hlayer : ∫⁻ ω, ENNReal.ofReal (Real.exp (θ * Y ω) - 1) ∂P =
      ∫⁻ t in Ioi 0, P {ω | t < Y ω} * ENNReal.ofReal (Real.exp (θ * t) * θ) := by
    have := lintegral_comp_eq_lintegral_meas_lt_mul P (f := Y)
      (g := fun t => Real.exp (θ * t) * θ)
      (Eventually.of_forall hY0) hYm.aemeasurable
      (fun t _ => (by fun_prop : Continuous (fun t : ℝ => Real.exp (θ * t) * θ)).intervalIntegrable
        0 t)
      (Eventually.of_forall fun t => (mul_pos (Real.exp_pos _) hθ).le)
    simpa only [hderiv] using this
  have hgauss := integrable_and_integral_exp_linear_sub_sq θ
  have hbound_layer : ∫⁻ t in Ioi 0, P {ω | t < Y ω} * ENNReal.ofReal (Real.exp (θ * t) * θ) ≤
      ENNReal.ofReal (θ * (Real.sqrt (2 * Real.pi) * Real.exp (θ ^ 2 / 2))) := by
    calc ∫⁻ t in Ioi 0, P {ω | t < Y ω} * ENNReal.ofReal (Real.exp (θ * t) * θ)
        ≤ ∫⁻ t in Ioi 0, ENNReal.ofReal (θ * Real.exp (θ * t - t ^ 2 / 2)) := by
          refine setLIntegral_mono' measurableSet_Ioi fun t ht => ?_
          calc P {ω | t < Y ω} * ENNReal.ofReal (Real.exp (θ * t) * θ)
              ≤ ENNReal.ofReal (Real.exp (-(t ^ 2) / 2)) *
                  ENNReal.ofReal (Real.exp (θ * t) * θ) := by
                gcongr
                exact htailY t ht
            _ = ENNReal.ofReal (θ * Real.exp (θ * t - t ^ 2 / 2)) := by
                rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
                congr 1
                rw [show θ * t - t ^ 2 / 2 = -(t ^ 2) / 2 + θ * t by ring, Real.exp_add]
                ring
      _ ≤ ∫⁻ t, ENNReal.ofReal (θ * Real.exp (θ * t - t ^ 2 / 2)) :=
          setLIntegral_le_lintegral _ _
      _ = ENNReal.ofReal (θ * (Real.sqrt (2 * Real.pi) * Real.exp (θ ^ 2 / 2))) := by
          rw [← hgauss.2, ofReal_integral_eq_lintegral_ofReal hgauss.1
            (Eventually.of_forall fun t => (mul_pos hθ (Real.exp_pos _)).le)]
  -- the exponential moment of `Y`
  have hexpY : ∫⁻ ω, ENNReal.ofReal (Real.exp (θ * Y ω)) ∂P ≤
      1 + ENNReal.ofReal (θ * (Real.sqrt (2 * Real.pi) * Real.exp (θ ^ 2 / 2))) := by
    have hsplit : ∀ ω, ENNReal.ofReal (Real.exp (θ * Y ω)) =
        1 + ENNReal.ofReal (Real.exp (θ * Y ω) - 1) := by
      intro ω
      have h1 : 1 ≤ Real.exp (θ * Y ω) := Real.one_le_exp (mul_nonneg hθ.le (hY0 ω))
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by linarith)]
      congr 1
      ring
    simp_rw [hsplit]
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one, hlayer]
    gcongr
  -- the lower-integral bound
  have hmain : ∫⁻ ω, ENNReal.ofReal (X ω) ^ (-q) ∂P ≤ ENNReal.ofReal C := by
    calc ∫⁻ ω, ENNReal.ofReal (X ω) ^ (-q) ∂P
        ≤ ∫⁻ ω, ENNReal.ofReal (a ^ (-q)) * ENNReal.ofReal (Real.exp (θ * Y ω)) ∂P := by
          refine lintegral_mono_ae (hpos.mono fun ω hω => ?_)
          rw [ENNReal.ofReal_rpow_of_pos hω, ← ENNReal.ofReal_mul (Real.rpow_nonneg ha.le _)]
          exact ENNReal.ofReal_le_ofReal (hpt ω hω)
      _ = ENNReal.ofReal (a ^ (-q)) * ∫⁻ ω, ENNReal.ofReal (Real.exp (θ * Y ω)) ∂P :=
          lintegral_const_mul _ (Real.measurable_exp.comp (hYm.const_mul θ)).ennreal_ofReal
      _ ≤ ENNReal.ofReal (a ^ (-q)) *
            (1 + ENNReal.ofReal (θ * (Real.sqrt (2 * Real.pi) * Real.exp (θ ^ 2 / 2)))) := by
          gcongr
      _ = ENNReal.ofReal C := by
          rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by positivity),
            ← ENNReal.ofReal_mul (Real.rpow_nonneg ha.le _)]
          congr 1
          simp only [C, hθdef]
          ring
  have hpen : ∫⁻ ω, (if X ω ≤ 0 then ∞ else ENNReal.ofReal (X ω) ^ (-q)) ∂P =
      ∫⁻ ω, ENNReal.ofReal (X ω) ^ (-q) ∂P := by
    refine lintegral_congr_ae (hpos.mono fun ω hω => ?_)
    simp [not_le.mpr hω]
  have hmeas : Measurable (fun ω => X ω ^ (-q)) := hX.pow_const _
  have hlint : ∫⁻ ω, ENNReal.ofReal (X ω ^ (-q)) ∂P =
      ∫⁻ ω, ENNReal.ofReal (X ω) ^ (-q) ∂P := by
    refine lintegral_congr_ae (hpos.mono fun ω hω => ?_)
    exact (ENNReal.ofReal_rpow_of_pos hω).symm
  have hnn : 0 ≤ᵐ[P] fun ω => X ω ^ (-q) :=
    hpos.mono fun ω hω => Real.rpow_nonneg hω.le _
  have hInt : Integrable (fun ω => X ω ^ (-q)) P := by
    refine ⟨hmeas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal hnn, hlint]
    exact lt_of_le_of_lt hmain ENNReal.ofReal_lt_top
  refine ⟨hC, hpen ▸ hmain, hmain, hInt, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hnn hmeas.aestronglyMeasurable, hlint]
  exact ENNReal.toReal_le_of_le_ofReal hC.le hmain

end GaussianAnalysis

end
