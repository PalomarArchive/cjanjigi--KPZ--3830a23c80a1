module

public import GreensCDRP.Frozen.Assumptions.EndpointInverseTemperatureHolderSeminorm
public import GreensCDRP.Frozen.Assumptions.EndpointHolderSeminorm
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Frozen.Assumptions.TimeSpaceBox
public import GreensCDRP.Frozen.Assumptions.WhiteNoise
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import GreensCDRP.Chaos.Moment.Weight

import GreensCDRP.Continuity.RnFieldCoordinateIncrements
import GreensCDRP.Continuity.RnFieldChartComparison
import GreensCDRP.Continuity.RnFieldChartBounds
import GreensCDRP.Continuity.RnFieldMomentFamily
import GreensCDRP.Continuity.RnFieldLowerJensen
import GreensCDRP.Continuity.RnFieldKCTransfer
import GreensCDRP.Chaos.Positivity.Positive
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.Tactic
import GreensCDRP.Continuity.RnFieldReciprocalIncrements
import GreensCDRP.Continuity.RnFieldIsotropicMomentAlgebra

/-! # Fixed-temperature reciprocal CDRP Hölder moments

The reciprocal argument of `prop:rncont` at order `p` retains the positive
envelope; Lyapunov bounds the negative envelope as used in `cor:growth`. -/

@[expose] public section
namespace GreensCDRP.Continuity
open MeasureTheory
open scoped ENNReal
universe u

/-- The fixed-temperature reciprocal moment has factors `D_{-8p}^{1/4}` and
`D_{2p}^{3/2}` at the same order `p` (`prop:rncont`, `cor:growth`). -/
theorem fixed_inv_moment_le (p σ : ℝ) (hp : 70 < p)
    (hσ : σ ∈ Set.Ioo 0 (1 / 14 - 5 / p)) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ), IsWhiteNoise P W →
      ∀ Z : Ω → C(↥timeOrderedQuadruples × ℝ, ℝ), IsNormalizedGreenField P W Z →
      ∀ T K β : ℝ, 1 < T → 1 < K →
        (∫⁻ ω, (endpointHolderSeminorm σ σ (timeSpaceBox T K)
            (fun a => (Z ω (⟨a.1, a.2.1⟩, β))⁻¹)) ^ p ∂P) ≤
          ENNReal.ofReal (C * (1 + |β|) ^ p * (T * K) ^ (5 * p / 2)) *
            (⨆ (r : ℝ) (hr : r ∈ Set.Icc 0 (2 * T)),
              ∫⁻ ω, momentWeight (-8 * p) (Z ω (⟨(0, 0, r, 0), hr.1⟩, β)) ∂P) ^ (1 / 4 : ℝ) *
            (⨆ (r : ℝ) (hr : r ∈ Set.Icc 0 (2 * T)),
              ∫⁻ ω, momentWeight (2 * p) (Z ω (⟨(0, 0, r, 0), hr.1⟩, β)) ∂P) ^ (3 / 2 : ℝ) := by
  have hp0 : 0 < p := by linarith
  obtain ⟨θ₁, hθ₁d⟩ : ∃ θ₁ : ℝ, θ₁ = 1 / 2 := ⟨_, rfl⟩
  obtain ⟨θ₂, hθ₂d⟩ : ∃ θ₂ : ℝ, θ₂ = 1 / 4 := ⟨_, rfl⟩
  have hθ₁ : θ₁ ∈ Set.Ioo 0 1 := by rw [hθ₁d]; constructor <;> norm_num
  have hθ₂ : θ₂ ∈ Set.Ioo 0 1 := by rw [hθ₂d]; constructor <;> norm_num
  have hθ : θ₁ + 2 * θ₂ = 1 := by rw [hθ₁d, hθ₂d]; norm_num
  have hpθ₁ : p / θ₁ = 2 * p := by rw [hθ₁d]; ring
  obtain ⟨Ci, hCi, hinc⟩ :=
    isRnField_coordinate_fixed_increment_moment_le.{u} (p / θ₁) (by rw [hpθ₁]; linarith)
  -- the orders `τ` of the chart increments (space, space, time, time)
  let τ : Fin 4 → ℝ := ![p / 2, p / 2, p / 14, p / 14]
  have hτ : ∀ i, ((2 + 2 : ℕ) : ℝ) < τ i := by
    intro i
    fin_cases i <;> simp [τ] <;> linarith
  obtain ⟨Ck, hk⟩ := kc_continuous_holder_moment_le.{u} 2 τ p hτ hp0
  let σv : Fin 4 → ℝ := ![σ, σ, σ, σ]
  have hsum : ∑ j, (τ j)⁻¹ = 32 / p := by
    simp only [τ, Fin.sum_univ_four, Matrix.cons_val]
    field_simp
    ring
  have hσv : ∀ i, σv i ∈ Set.Ioo 0 (τ i * (1 - ∑ j, (τ j)⁻¹) / p) := by
    rw [hsum]
    have e2 : p / 2 * (1 - 32 / p) / p = 1 / 2 - 16 / p := by field_simp; ring
    have e14 : p / 14 * (1 - 32 / p) / p = 1 / 14 - 16 / p / 7 := by field_simp; ring
    have r2 : 16 / p = 16 / 5 * (5 / p) := by ring
    have r14 : 16 / p / 7 = 16 / 35 * (5 / p) := by ring
    have h5 : 0 < 5 / p := by positivity
    intro i
    fin_cases i
    · simp only [σv, τ, Fin.zero_eta, Matrix.cons_val, e2]
      exact ⟨hσ.1, by linarith [hσ.1, hσ.2]⟩
    · simp only [σv, τ, Fin.mk_one, Matrix.cons_val, e2]
      exact ⟨hσ.1, by linarith [hσ.1, hσ.2]⟩
    · simp only [σv, τ, Fin.reduceFinMk, Matrix.cons_val, e14]
      exact ⟨hσ.1, by linarith [hσ.1, hσ.2]⟩
    · simp only [σv, τ, Fin.reduceFinMk, Matrix.cons_val, e14]
      exact ⟨hσ.1, by linarith [hσ.1, hσ.2]⟩
  set Ck' : ℝ := max (Ck σv) 0
  have hCk' : 0 ≤ Ck' := le_max_right _ _
  refine ⟨Ci ^ θ₁ * Ck' * 2 ^ p + 1, by positivity, ?_⟩
  intro Ω _ P _ W hW Z hZ T K β hT hK
  have hT1 : 1 ≤ T := hT.le
  have hK1 : 1 ≤ K := hK.le
  set D8 : ℝ≥0∞ := ⨆ (r : ℝ) (hr : r ∈ Set.Icc 0 (2 * T)),
    ∫⁻ ω, momentWeight (-8 * p) (Z ω (⟨(0, 0, r, 0), hr.1⟩, β)) ∂P with hD8
  set D2 : ℝ≥0∞ := ⨆ (r : ℝ) (hr : r ∈ Set.Icc 0 (2 * T)),
    ∫⁻ ω, momentWeight (2 * p) (Z ω (⟨(0, 0, r, 0), hr.1⟩, β)) ∂P with hD2
  have hD8_1 : 1 ≤ D8 := IsNormalizedGreenField.one_le_moment_envelope hZ (-8 * p) (2 * T) β (by linarith)
  have hD2_1 : 1 ≤ D2 := IsNormalizedGreenField.one_le_moment_envelope hZ (2 * p) (2 * T) β (by linarith)
  have hRpos : 0 < (Ci ^ θ₁ * Ck' * 2 ^ p + 1) * (1 + |β|) ^ p * (T * K) ^ (5 * p / 2) := by
    positivity
  have hne : ENNReal.ofReal ((Ci ^ θ₁ * Ck' * 2 ^ p + 1) * (1 + |β|) ^ p *
      (T * K) ^ (5 * p / 2)) ≠ 0 := (ENNReal.ofReal_pos.mpr hRpos).ne'
  -- the trivial case: an infinite envelope
  by_cases hfin : D8 = ⊤ ∨ D2 = ⊤
  · have h14 : D8 ^ (1 / 4 : ℝ) ≠ 0 :=
      (lt_of_lt_of_le one_pos (ENNReal.one_le_rpow hD8_1 (by norm_num))).ne'
    have h32 : D2 ^ (3 / 2 : ℝ) ≠ 0 :=
      (lt_of_lt_of_le one_pos (ENNReal.one_le_rpow hD2_1 (by norm_num))).ne'
    refine le_top.trans (le_of_eq ?_)
    symm
    rcases hfin with h | h
    · rw [h, ENNReal.top_rpow_of_pos (by norm_num), ENNReal.mul_top hne]
      exact ENNReal.mul_eq_top.mpr (Or.inr ⟨rfl, h32⟩)
    · rw [h, ENNReal.top_rpow_of_pos (by norm_num)]
      exact ENNReal.mul_top (mul_ne_zero hne h14)
  have hD8t : D8 ≠ ⊤ := fun h => hfin (Or.inl h)
  have hD2t : D2 ≠ ⊤ := fun h => hfin (Or.inr h)
  -- the chaos representative, positivity, and the envelopes
  obtain ⟨I, hI, V, hV, hrep⟩ := IsNormalizedGreenField.exists_chaosFamily hZ
  have hpos := isRnField_ae_positive Ω P W hW Z hZ
  set b : ℝ := -p / θ₂ with hb
  have hb0 : b < 0 := by rw [hb]; exact div_neg_of_neg_of_pos (by linarith) hθ₂.1
  have hb8 : -8 * p = 2 * b := by rw [hb, hθ₂d]; ring
  set Dm : ℝ≥0∞ := ⨆ (r : ℝ) (hr : r ∈ Set.Icc 0 (2 * T)),
    ∫⁻ ω, momentWeight b (Z ω (⟨(0, 0, r, 0), hr.1⟩, β)) ∂P with hDm
  have hDmD8 : Dm ≤ D8 ^ ((1 : ℝ) / 2) :=
    moment_envelope_le_sqrt_double (fun r hr ω => Z ω (⟨(0, 0, r, 0), hr.1⟩, β)) hb0 hb8
  have hDm_fin : Dm < ⊤ :=
    lt_of_le_of_lt hDmD8 (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hD8t)
  have hDm1 : 1 ≤ Dm := IsNormalizedGreenField.one_le_moment_envelope hZ b (2 * T) β (by linarith)
  set Dp : ℝ≥0∞ := ⨆ (r : ℝ) (hr : r ∈ Set.Icc 0 (2 * T)),
    ∫⁻ ω, ENNReal.ofReal |Z ω (⟨(0, 0, r, 0), hr.1⟩, β)| ^ (p / θ₁) ∂P with hDp
  have hDpD2 : Dp = D2 := by
    rw [hDp, hD2]
    refine iSup_congr fun r => iSup_congr fun hr => lintegral_congr fun ω => ?_
    rw [momentWeight_of_pos (by linarith), hpθ₁]
  have hDp_fin : Dp < ⊤ := by rw [hDpD2]; exact lt_top_iff_ne_top.mpr hD2t
  -- the chart and the reciprocal field on it
  obtain ⟨e, he⟩ := exists_timeSpaceBox_fixed_kc_homeomorph T K (by linarith) (by linarith)
  set f : Ω → ↥(timeSpaceBox T K) → ℝ := fun ω a => (Z ω (⟨a.1, a.2.1⟩, β))⁻¹ with hf
  let F : Ω → ↥(kolmogorovChentsovIndexSet 2 0) → ℝ := fun ω r => f ω (e r)
  have hv : Continuous fun r : ↥(kolmogorovChentsovIndexSet 2 0) => (e r).1 :=
    continuous_subtype_val.comp e.continuous
  have hΦ : Continuous (fun r : ↥(kolmogorovChentsovIndexSet 2 0) =>
      ((⟨(e r).1, (e r).2.1⟩ : ↥timeOrderedQuadruples), β)) :=
    (Continuous.subtype_mk hv _).prodMk continuous_const
  have hFc : ∀ᵐ ω ∂P, Continuous (F ω) := by
    filter_upwards [hpos] with ω hω
    exact ((Z ω).continuous.comp hΦ).inv₀ fun r => (hω _ _ _ _ _ _).ne'
  have hFm : ∀ r, Measurable fun ω => F ω r := fun r =>
    ((ContinuousMap.measurable_eval _).comp hZ.1).inv
  set L : ℝ := 2 ^ p * T ^ (2 * p) * K ^ p with hL
  set A : ℝ := Ci ^ θ₁ * |β| ^ p * L * Dp.toReal ^ θ₁ * Dm.toReal ^ (2 * θ₂) with hA
  have hA0 : 0 ≤ A := by positivity
  -- the increment bound of the reciprocal in chart coordinates
  have hincF : ∀ r s : ↥(kolmogorovChentsovIndexSet 2 0),
      ∫⁻ ω, ENNReal.ofReal |F ω s - F ω r| ^ p ∂P ≤
        ENNReal.ofReal (A * ∑ i, |s.1 i - r.1 i| ^ τ i) := by
    intro r s
    have hcb := inv_chart_bound_fixed hW hZ hI hV hrep hpos hp0 hθ₁ hθ₂ hθ hCi.le hT1 hK1
      hDp_fin (fun s₁ y₁ t₁ x₁ s₂ y₂ t₂ x₂ h₁ h₂ =>
        hinc Ω P W hW Z hZ T K β s₁ y₁ t₁ x₁ s₂ y₂ t₂ x₂ h₁ h₂ hT1 hK1)
      hDm hDm_fin hDm1 e he r s
    refine hcb.trans (le_of_eq ?_)
    congr 1
    rw [Fin.sum_univ_four]
    simp only [τ, Matrix.cons_val, A, L]
  -- Kolmogorov–Chentsov at order `p`
  have hKC := hk 0 ⟨le_rfl, one_pos⟩ Ω P F hFc hFm A hA0 hincF σv hσv
  have hcmp : ∀ ω, endpointHolderSeminorm σ σ (timeSpaceBox T K) (f ω) ≤
      ⨆ (r : ↥(kolmogorovChentsovIndexSet 2 0)) (s : ↥(kolmogorovChentsovIndexSet 2 0)) (_ : r ≠ s),
        ENNReal.ofReal (|F ω s - F ω r| / ∑ i, |s.1 i - r.1 i| ^ σv i) := fun ω =>
    holderSYTX_le_chart (by linarith) (by linarith) hσ.1 hσ.1 e he (f ω)
  have hDpθ : ENNReal.ofReal (Dp.toReal ^ θ₁) ≤ D2 ^ (3 / 2 : ℝ) := by
    rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hθ₁.1.le,
      ENNReal.ofReal_toReal hDp_fin.ne, hDpD2, hθ₁d]
    exact ENNReal.rpow_le_rpow_of_exponent_le hD2_1 (by norm_num)
  have hDmθ : ENNReal.ofReal (Dm.toReal ^ (2 * θ₂)) ≤ D8 ^ (1 / 4 : ℝ) := by
    rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by positivity),
      ENNReal.ofReal_toReal hDm_fin.ne]
    calc Dm ^ (2 * θ₂) ≤ (D8 ^ ((1 : ℝ) / 2)) ^ (2 * θ₂) :=
          ENNReal.rpow_le_rpow hDmD8 (by positivity)
      _ = D8 ^ (1 / 4 : ℝ) := by rw [← ENNReal.rpow_mul, hθ₂d]; norm_num
  have hTK : T ^ (2 * p) * K ^ p ≤ (T * K) ^ (5 * p / 2) := by
    rw [Real.mul_rpow (by linarith) (by linarith)]
    exact mul_le_mul (Real.rpow_le_rpow_of_exponent_le hT1 (by linarith))
      (Real.rpow_le_rpow_of_exponent_le hK1 (by linarith)) (by positivity) (by positivity)
  have hβ1 : |β| ^ p ≤ (1 + |β|) ^ p :=
    Real.rpow_le_rpow (abs_nonneg _) (by linarith [abs_nonneg β]) hp0.le
  have hreal : Ci ^ θ₁ * |β| ^ p * L * Ck' ≤
      (Ci ^ θ₁ * Ck' * 2 ^ p + 1) * (1 + |β|) ^ p * (T * K) ^ (5 * p / 2) := by
    calc Ci ^ θ₁ * |β| ^ p * L * Ck'
        = (Ci ^ θ₁ * Ck' * 2 ^ p) * |β| ^ p * (T ^ (2 * p) * K ^ p) := by rw [hL]; ring
      _ ≤ (Ci ^ θ₁ * Ck' * 2 ^ p + 1) * (1 + |β|) ^ p * (T * K) ^ (5 * p / 2) :=
        mul_le_mul (mul_le_mul (by linarith) hβ1 (by positivity) (by positivity)) hTK
          (by positivity) (by positivity)
  calc (∫⁻ ω, (endpointHolderSeminorm σ σ (timeSpaceBox T K) (f ω)) ^ p ∂P)
      ≤ ∫⁻ ω, (⨆ (r : ↥(kolmogorovChentsovIndexSet 2 0)) (s : ↥(kolmogorovChentsovIndexSet 2 0)) (_ : r ≠ s),
          ENNReal.ofReal (|F ω s - F ω r| / ∑ i, |s.1 i - r.1 i| ^ σv i)) ^ p ∂P :=
        lintegral_mono fun ω => ENNReal.rpow_le_rpow (hcmp ω) hp0.le
    _ ≤ ENNReal.ofReal (A * Ck') :=
        hKC.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (le_max_left _ _) hA0))
    _ = ENNReal.ofReal (Ci ^ θ₁ * |β| ^ p * L * Ck') *
          ENNReal.ofReal (Dm.toReal ^ (2 * θ₂)) * ENNReal.ofReal (Dp.toReal ^ θ₁) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [hA]
        ring
    _ ≤ _ := mul_le_mul' (mul_le_mul' (ENNReal.ofReal_le_ofReal hreal) hDmθ) hDpθ

end GreensCDRP.Continuity
end
