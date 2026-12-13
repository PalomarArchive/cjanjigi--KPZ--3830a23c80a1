module

public import GreensCDRP.Frozen.Assumptions.ChaosSeriesSum
public import GreensCDRP.Frozen.Assumptions.MultipleWienerIntegral
public import GreensCDRP.Frozen.Assumptions.RhoK
public import GreensCDRP.Frozen.Assumptions.WhiteNoise
public import Mathlib.Analysis.SpecialFunctions.Exp

import GreensCDRP.Chaos.Moment.TemperatureFourth
import Mathlib.Tactic

/-!
# Run 087 intake: mom_BB

Normalized chaos temperature increments satisfy moment bounds controlled by the chaos envelope.

Origin: Run 086 (drafting), audited in Run 087 (group IMa)
-/

open MeasureTheory
open scoped ENNReal

public section

namespace GreensCDRP

universe u

theorem normalized_chaos_temperature_increment_moment_le :
    ∀ p : ℝ, 4 ≤ p → ∃ C : ℝ, 0 < C ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω)
        (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ),
        IsWhiteNoise P W →
        ∀ I : (k : ℕ) →
          (Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)) →L[ℝ] Lp ℝ 2 P),
        (∀ k, IsMultipleWienerIntegral P W k (I k)) →
        ∀ (β₁ β₂ : ℝ) (V₁ V₂ : ℝ → ℝ → Lp ℝ 2 P),
        (∀ r z : ℝ, 0 ≤ r → HasChaosSeriesSum P I β₁
          (fun k q => rhoK k 0 0 r z q / heat r z) (V₁ r z)) →
        (∀ r z : ℝ, 0 ≤ r → HasChaosSeriesSum P I β₂
          (fun k q => rhoK k 0 0 r z q / heat r z) (V₂ r z)) →
        ∀ t x : ℝ, 0 ≤ t →
        (∫⁻ ω, ENNReal.ofReal |V₁ t x ω - V₂ t x ω| ^ p ∂P) ≤
          ENNReal.ofReal (C * t ^ (p / 4) * |β₁ - β₂| ^ p *
            Real.exp (C * |β₁| ^ p * t ^ (p / 4))) *
            (⨆ (r : ℝ) (_hr : r ∈ Set.Icc 0 t),
              ∫⁻ ω,
                (if p = 0 then 1 else if p < 0 ∧ 1 + V₂ r 0 ω ≤ 0 then ∞
                  else ENNReal.ofReal |1 + V₂ r 0 ω| ^ p) ∂P) :=
by
  intro p hp
  obtain ⟨A, hA, hbound⟩ := normalized_chaos_temperature_increment_fourth_le.{u} p
    (by linarith)
  let C := A * Real.exp A + A
  have hC : 0 < C := by dsimp [C]; positivity
  have hAC : A ≤ C := by
    dsimp [C]
    linarith [mul_nonneg hA.le (Real.exp_nonneg A)]
  have hAEC : A * Real.exp A ≤ C := by dsimp [C]; linarith
  refine ⟨C, hC, ?_⟩
  intro Ω m P W hW I hI β₁ β₂ V₁ V₂ hV₁ hV₂ t x ht
  have hb := hbound Ω P W hW I hI β₁ β₂ V₁ V₂ hV₁ hV₂ t x ht
  have hu : 0 ≤ β₁ ^ 4 * t := mul_nonneg (by positivity) ht
  have heq : (β₁ ^ 4 * t) ^ (p / 4) = |β₁| ^ p * t ^ (p / 4) := by
    rw [Real.mul_rpow (by positivity) ht]
    have hpow : (β₁ ^ 4) ^ (p / 4) = |β₁| ^ p := by
      rw [← Even.pow_abs (by decide : Even 4), ← Real.rpow_natCast,
        ← Real.rpow_mul (abs_nonneg β₁)]
      congr 1
      ring
    rw [hpow]
  have hpoly : β₁ ^ 4 * t ≤ 1 + |β₁| ^ p * t ^ (p / 4) := by
    rw [← heq]
    by_cases hsmall : β₁ ^ 4 * t ≤ 1
    · exact hsmall.trans (le_add_of_nonneg_right (Real.rpow_nonneg hu _))
    · have hh := Real.rpow_le_rpow_of_exponent_le (le_of_not_ge hsmall)
        (show (1 : ℝ) ≤ p / 4 by linarith)
      rw [Real.rpow_one] at hh
      exact hh.trans (le_add_of_nonneg_left zero_le_one)
  have hv : 0 ≤ |β₁| ^ p * t ^ (p / 4) := by positivity
  have ha : A * Real.exp (A * β₁ ^ 4 * t) ≤
      C * Real.exp (C * |β₁| ^ p * t ^ (p / 4)) := by
    have harg : A * β₁ ^ 4 * t ≤ A + A * (|β₁| ^ p * t ^ (p / 4)) := by
      nlinarith [mul_le_mul_of_nonneg_left hpoly hA.le]
    calc
      A * Real.exp (A * β₁ ^ 4 * t) ≤
          A * Real.exp (A + A * (|β₁| ^ p * t ^ (p / 4))) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr harg) hA.le
      _ = (A * Real.exp A) * Real.exp (A * (|β₁| ^ p * t ^ (p / 4))) := by
        rw [Real.exp_add]
        ring
      _ ≤ C * Real.exp (C * (|β₁| ^ p * t ^ (p / 4))) :=
        mul_le_mul hAEC
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hAC hv))
          (Real.exp_nonneg _) hC.le
      _ = _ := by ring_nf
  apply hb.trans
  refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
  calc
    A * t ^ (p / 4) * |β₁ - β₂| ^ p * Real.exp (A * β₁ ^ 4 * t) =
        (A * Real.exp (A * β₁ ^ 4 * t)) * (t ^ (p / 4) * |β₁ - β₂| ^ p) := by ring
    _ ≤ (C * Real.exp (C * |β₁| ^ p * t ^ (p / 4))) *
        (t ^ (p / 4) * |β₁ - β₂| ^ p) :=
      mul_le_mul_of_nonneg_right ha (by positivity)
    _ = _ := by ring

end GreensCDRP

end
