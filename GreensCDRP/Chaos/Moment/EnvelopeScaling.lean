module

public import GreensCDRP.Frozen.Assumptions.ChaosSeriesSum
public import GreensCDRP.Frozen.Assumptions.MultipleWienerIntegral
public import GreensCDRP.Frozen.Assumptions.RhoK
public import GreensCDRP.Frozen.Assumptions.WhiteNoise
public import Mathlib.Analysis.SpecialFunctions.Exp

import GreensCDRP.Chaos.Law.Root
import GreensCDRP.WalshChaos.ChaosSumConventions
import Mathlib.Tactic

/-!
# Run 087 intake: mom_MBscale

Normalized chaos moment envelopes satisfy temperature scaling and monotonicity in horizon and temperature.

Origin: Run 086 (drafting), audited in Run 087 (group IMa)
-/

open MeasureTheory
open scoped ENNReal

public section

namespace GreensCDRP

universe u

theorem normalized_chaos_envelope_scale :
    ∀ p : ℝ,
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω)
        (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ),
        IsWhiteNoise P W →
        ∀ I : (k : ℕ) →
          (Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)) →L[ℝ] Lp ℝ 2 P),
        (∀ k, IsMultipleWienerIntegral P W k (I k)) →
        ∀ V : ℝ → ℝ → Lp ℝ 2 P,
        (∀ β r : ℝ, 0 ≤ r → HasChaosSeriesSum P I β
          (fun k q => rhoK k 0 0 r 0 q / heat r 0) (V β r)) →
        ∀ T β : ℝ, 0 ≤ T →
        let w : ℝ → ℝ≥0∞ := fun z =>
          if p = 0 then 1 else if p < 0 ∧ z ≤ 0 then ∞ else ENNReal.ofReal |z| ^ p
        let D : ℝ → ℝ → ℝ≥0∞ := fun H b =>
          ⨆ (r : ℝ) (_hr : r ∈ Set.Icc 0 H), ∫⁻ ω, w (1 + V b r ω) ∂P
        D T β = D (T * β ^ 4) 1 := by
  intro p Ω m P W hW I hI V hV T β hT
  classical
  let w : ℝ → ℝ≥0∞ := fun z =>
    if p = 0 then 1 else if p < 0 ∧ z ≤ 0 then ∞ else ENNReal.ofReal |z| ^ p
  let F : ℝ → ℝ → ℝ≥0∞ := fun b r => ∫⁻ ω, w (1 + V b r ω) ∂P
  change (⨆ (r : ℝ) (_ : r ∈ Set.Icc 0 T), F β r) =
    ⨆ (r : ℝ) (_ : r ∈ Set.Icc 0 (T * β ^ 4)), F 1 r
  have hw : Measurable w := by
    by_cases hz : p = 0
    · simp only [w, hz, ↓reduceIte]
      exact measurable_const
    · by_cases hn : p < 0
      · simp only [w, hz, hn, true_and, ↓reduceIte]
        exact Measurable.ite (measurableSet_le measurable_id measurable_const)
          measurable_const ((ENNReal.measurable_ofReal.comp continuous_abs.measurable).pow_const p)
      · simp only [w, hz, hn, false_and, ↓reduceIte]
        exact (ENNReal.measurable_ofReal.comp continuous_abs.measurable).pow_const p
  have hzero (b : ℝ) : V b 0 = 0 :=
    hasChaosSeriesSum_unique P I b _ (V b 0) 0 (hV b 0 le_rfl)
      (by simpa only [sub_self] using
        hasChaosSeriesSum_normalized_diagonal P I 0 0 0 b)
  have hpoint (r : ℝ) (hr : 0 ≤ r) : F β r = F 1 (β ^ 4 * r) := by
    by_cases hb : β = 0
    · subst β
      have hz := chaosSeriesSum_eq_zero_of_beta_eq_zero P I _ (V 0 r) (hV 0 r hr)
      simp only [zero_pow (by decide : (4 : ℕ) ≠ 0), zero_mul]
      dsimp only [F]
      rw [hz, hzero 1]
    · by_cases hz : r = 0
      · subst r
        simp only [mul_zero]
        dsimp only [F]
        rw [hzero β, hzero 1]
      · have hd := normalized_chaos_temperature_root_identDistrib P W I 0 0 r 0 β
          (V β r) (V 1 (β ^ 4 * r)) hW (fun k _ => hI k)
          (lt_of_le_of_ne hr (Ne.symm hz)) hb
          (by simpa only [sub_zero, sub_self] using hV β r hr)
          (by simpa only [sub_zero, sub_self] using
            hV 1 (β ^ 4 * r) (mul_nonneg (by positivity) hr))
        exact (hd.comp hw).lintegral_eq
  apply le_antisymm
  · refine iSup₂_le fun r hr => ?_
    rw [hpoint r hr.1]
    exact le_iSup₂_of_le (β ^ 4 * r)
      ⟨mul_nonneg (by positivity) hr.1,
        (mul_le_mul_of_nonneg_left hr.2 (by positivity)).trans_eq (mul_comm _ _)⟩ le_rfl
  · refine iSup₂_le fun r hr => ?_
    by_cases hb : β = 0
    · subst β
      have hrzero : r = 0 := by simpa using hr
      subst r
      have hh := hpoint 0 le_rfl
      simp only [mul_zero] at hh
      rw [← hh]
      exact le_iSup₂_of_le (0 : ℝ) ⟨le_rfl, hT⟩ le_rfl
    · have hc : 0 < β ^ 4 := pow_pos (abs_pos.mpr hb) 4 |>.trans_eq
        (by rw [Even.pow_abs (by decide : Even 4)])
      have hrt : r / β ^ 4 ∈ Set.Icc 0 T := by
        constructor
        · exact div_nonneg hr.1 hc.le
        · exact (div_le_iff₀ hc).mpr hr.2
      have he : β ^ 4 * (r / β ^ 4) = r := by field_simp
      rw [← he, ← hpoint (r / β ^ 4) hrt.1]
      exact le_iSup₂_of_le (r / β ^ 4) hrt le_rfl

theorem chaos_envelope_mono_horizon {Ω : Type u} [MeasurableSpace Ω]
    (P : Measure Ω) (Z : ℝ → ℝ → Ω → ℝ) (p H₁ H₂ β : ℝ) (hH : H₁ ≤ H₂) :
    (⨆ (r : ℝ) (_hr : r ∈ Set.Icc 0 H₁), ∫⁻ ω,
      (if p = 0 then 1 else if p < 0 ∧ Z β r ω ≤ 0 then ∞
        else ENNReal.ofReal |Z β r ω| ^ p) ∂P) ≤
    (⨆ (r : ℝ) (_hr : r ∈ Set.Icc 0 H₂), ∫⁻ ω,
      (if p = 0 then 1 else if p < 0 ∧ Z β r ω ≤ 0 then ∞
        else ENNReal.ofReal |Z β r ω| ^ p) ∂P) := by
  refine iSup₂_le fun r hr => ?_
  exact le_iSup₂_of_le r ⟨hr.1, hr.2.trans hH⟩ le_rfl

theorem normalized_chaos_envelope_mono_temperature :
    ∀ p : ℝ,
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω)
        (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ),
        IsWhiteNoise P W →
        ∀ I : (k : ℕ) →
          (Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)) →L[ℝ] Lp ℝ 2 P),
        (∀ k, IsMultipleWienerIntegral P W k (I k)) →
        ∀ V : ℝ → ℝ → Lp ℝ 2 P,
        (∀ β r : ℝ, 0 ≤ r → HasChaosSeriesSum P I β
          (fun k q => rhoK k 0 0 r 0 q / heat r 0) (V β r)) →
        ∀ T β B : ℝ, 0 ≤ T → |β| ≤ B →
        let w : ℝ → ℝ≥0∞ := fun z =>
          if p = 0 then 1 else if p < 0 ∧ z ≤ 0 then ∞ else ENNReal.ofReal |z| ^ p
        let D : ℝ → ℝ → ℝ≥0∞ := fun H b =>
          ⨆ (r : ℝ) (_hr : r ∈ Set.Icc 0 H), ∫⁻ ω, w (1 + V b r ω) ∂P
        D T β ≤ D T B := by
  intro p Ω m P W hW I hI V hV T β B hT hβ
  have h1 := normalized_chaos_envelope_scale p Ω P W hW I hI V hV T β hT
  have h2 := normalized_chaos_envelope_scale p Ω P W hW I hI V hV T B hT
  dsimp only at h1 h2 ⊢
  rw [h1, h2]
  have h4 : β ^ 4 ≤ B ^ 4 := by
    have hh := pow_le_pow_left₀ (abs_nonneg β) hβ 4
    rwa [Even.pow_abs (by decide : Even 4)] at hh
  exact chaos_envelope_mono_horizon P (fun b r ω => 1 + V b r ω)
    p (T * β ^ 4) (T * B ^ 4) 1 (mul_le_mul_of_nonneg_left h4 hT)

end GreensCDRP

end
