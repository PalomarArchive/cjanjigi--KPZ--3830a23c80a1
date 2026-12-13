module

public import GreensCDRP.Frozen.Assumptions.EndpointInverseTemperatureHolderSeminorm
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Frozen.Assumptions.TimeSpaceBox
public import GreensCDRP.Frozen.Assumptions.WhiteNoise
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

import GreensCDRP.Continuity.RnFieldCoordinateIncrements
import GreensCDRP.Continuity.RnFieldChartComparison
import GreensCDRP.Continuity.RnFieldChartBounds
import GreensCDRP.Continuity.RnFieldMomentFamily
import GreensCDRP.Continuity.RnFieldLowerJensen
import GreensCDRP.Continuity.RnFieldKCTransfer
import GreensCDRP.Chaos.Positivity.Positive
import GreensCDRP.Chaos.Positivity.NegativeEnvelope
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.Tactic
import GreensCDRP.Continuity.RnFieldReciprocalIncrements

/-! # CDRP reciprocal Hölder moments from a raised internal order

The reciprocal argument of `prop:rncont` uses three-factor Hölder and the
chart of `eq:fcases`. Under amended D2/E13, Kolmogorov–Chentsov at
`q ≥ 33p/5` precedes Jensen and the comparison of negative envelopes.
The same-order estimates for `cor:growth` are proved separately. -/

@[expose] public section
namespace GreensCDRP
open MeasureTheory
open scoped ENNReal
universe u

open Continuity

/-- The reciprocal Hölder bound at order `p` follows from chart moments at
`q ≥ 33p/5`, retaining the stated negative envelope (amended D2/E13, `prop:rncont`). -/
theorem isRnField_inv_holder_moment_le :
    ∀ p α γ η θ₁ θ₂ : ℝ, 70 < p → α ∈ Set.Ioo 0 (1 / 14 - 5 / p) →
      γ ∈ Set.Ioo 0 (1 / 2 - 5 / p) → η ∈ Set.Ioo 0 (1 - 5 / p) →
      θ₁ ∈ Set.Ioo 0 1 → θ₂ ∈ Set.Ioo 0 1 → θ₁ + 2 * θ₂ = 1 →
      ∀ q : ℝ, (33 / 5 : ℝ) * p ≤ q → ∃ C : ℝ, 0 < C ∧
        ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ), IsWhiteNoise P W →
        ∀ Z : Ω → C(↥timeOrderedQuadruples × ℝ, ℝ), IsNormalizedGreenField P W Z →
        ∀ T K B : ℝ, 1 ≤ T → 1 ≤ K → 1 ≤ B →
          let a := -2 * q / θ₂
          let w : ℝ → ℝ≥0∞ := fun z =>
            if a = 0 then 1 else if a < 0 ∧ z ≤ 0 then ∞ else ENNReal.ofReal |z| ^ a
          let D : ℝ≥0∞ := ⨆ (r : ℝ) (hr : r ∈ Set.Icc 0 (2 * T)),
            ∫⁻ ω, w (Z ω (⟨(0, 0, r, 0), hr.1⟩, B)) ∂P
          (∫⁻ ω, (endpointInverseTemperatureHolderSeminorm α γ η (timeSpaceBox T K ×ˢ Set.Icc (-B) B)
            (fun u => (Z ω (⟨u.1.1, u.2.1.1⟩, u.1.2))⁻¹)) ^ p ∂P) ≤
            ENNReal.ofReal (C * Real.exp
              (C * B ^ (p / θ₁) * T ^ (p / (4 * θ₁))) * K ^ p) *
                D ^ (2 * θ₂ * p / q) := by
  intro p α γ η θ₁ θ₂ hp hα hγ hη hθ₁ hθ₂ hθ q hq
  have hp0 : 0 < p := by linarith
  have h5p : 0 < 5 / p := by positivity
  have hq0 : 0 < q := by linarith
  have hpq : p ≤ q := by linarith
  have hpq0 : 0 ≤ p / q := by positivity
  have h33 : 33 / q ≤ 5 / p := by
    rw [div_le_div_iff₀ hq0 hp0]; linarith
  have hθ₁0 : 0 < θ₁ := hθ₁.1
  have hθ₂0 : 0 < θ₂ := hθ₂.1
  -- the order of the positive increments in the Hölder step
  set q₁ : ℝ := q / θ₁ with hq₁
  have hqq : q ≤ q₁ := by
    rw [hq₁, le_div_iff₀ hθ₁0]; nlinarith [hθ₁.2]
  have hq₁θ : q₁ * θ₁ = q := by rw [hq₁]; field_simp
  obtain ⟨Ci, hCi, hinc⟩ := isRnField_coordinate_increment_moment_le.{u} q₁ (by linarith)
  -- the orders `τ` of the chart increments of the reciprocal (space, space, temperature, time)
  let τ : Fin 5 → ℝ := ![q / 2, q / 2, q, q / 14, q / 14]
  have hτ : ∀ i, ((3 + 2 : ℕ) : ℝ) < τ i := by
    intro i
    fin_cases i <;> simp [τ] <;> linarith
  obtain ⟨Ck, hk⟩ := kc_continuous_holder_moment_le.{u} 3 τ q hτ hq0
  let σ : Fin 5 → ℝ := ![γ, γ, η, α, α]
  have hsum : ∑ j, (τ j)⁻¹ = 33 / q := by
    simp only [τ, Fin.sum_univ_five, Matrix.cons_val]
    field_simp
    ring
  have hσ : ∀ i, σ i ∈ Set.Ioo 0 (τ i * (1 - ∑ j, (τ j)⁻¹) / q) := by
    rw [hsum]
    have e2 : q / 2 * (1 - 33 / q) / q = (1 - 33 / q) / 2 := by field_simp
    have e1 : q * (1 - 33 / q) / q = 1 - 33 / q := by field_simp
    have e14 : q / 14 * (1 - 33 / q) / q = (1 - 33 / q) / 14 := by field_simp
    intro i
    fin_cases i
    · simp only [σ, τ, Fin.zero_eta, Matrix.cons_val, e2]
      exact ⟨hγ.1, by linarith [hγ.2]⟩
    · simp only [σ, τ, Fin.mk_one, Matrix.cons_val, e2]
      exact ⟨hγ.1, by linarith [hγ.2]⟩
    · simp only [σ, τ, Fin.reduceFinMk, Matrix.cons_val, e1]
      exact ⟨hη.1, by linarith [hη.2]⟩
    · simp only [σ, τ, Fin.reduceFinMk, Matrix.cons_val, e14]
      exact ⟨hα.1, by linarith [hα.2]⟩
    · simp only [σ, τ, Fin.reduceFinMk, Matrix.cons_val, e14]
      exact ⟨hα.1, by linarith [hα.2]⟩
  set Ck' : ℝ := max (Ck σ) 0
  have hCk' : 0 ≤ Ck' := le_max_right _ _
  set Cm : ℝ := Ci ^ θ₁ + Ci with hCm
  have hCm0 : 0 ≤ Cm := by positivity
  refine ⟨(Cm * Ck') ^ (p / q) * 8 ^ p * 24 + p / q * Cm + 1, by positivity, ?_⟩
  intro Ω _ P _ W hW Z hZ T K B hT hK hB a w D
  have hT0 : 0 ≤ T := by linarith
  have hB0 : 0 ≤ B := by linarith
  -- the chaos representative, positivity, and the negative envelopes
  obtain ⟨I, hI, V, hV, hrep⟩ := IsNormalizedGreenField.exists_chaosFamily hZ
  have hpos := isRnField_ae_positive Ω P W hW Z hZ
  have hroot : ∀ c r : ℝ, 0 ≤ r → HasChaosSeriesSum P I c
      (fun k q => rhoK k 0 0 r 0 q / heat r 0) (V c 0 0 r 0) := fun c r hr => by
    simpa only [sub_zero] using hV c 0 0 r 0 hr
  set b : ℝ := -q / θ₂ with hb
  have hb0 : b < 0 := by rw [hb]; exact div_neg_of_neg_of_pos (by linarith) hθ₂0
  set Dm : ℝ≥0∞ := ⨆ (r : ℝ) (hr : r ∈ Set.Icc 0 (2 * T)),
    ∫⁻ ω, momentWeight b (Z ω (⟨(0, 0, r, 0), hr.1⟩, B)) ∂P with hDm
  set Dp : ℝ≥0∞ := ⨆ (r : ℝ) (hr : r ∈ Set.Icc 0 (2 * T)),
    ∫⁻ ω, momentWeight (2 * b) (Z ω (⟨(0, 0, r, 0), hr.1⟩, B)) ∂P with hDp
  have hab : -2 * q / θ₂ = 2 * b := by rw [hb]; ring
  have hDw : D = Dp := by
    show (⨆ (r : ℝ) (hr : r ∈ Set.Icc 0 (2 * T)),
      ∫⁻ ω, momentWeight (-2 * q / θ₂) (Z ω (⟨(0, 0, r, 0), hr.1⟩, B)) ∂P) = Dp
    rw [hab]
  have hneg := normalized_chaos_negative_envelope.{u} b hb0 Ω P W hW I hI
    (fun c r => V c 0 0 r 0) hroot (2 * T) B (by linarith)
  have hneg2 := normalized_chaos_negative_envelope.{u} (2 * b) (by linarith) Ω P W hW I hI
    (fun c r => V c 0 0 r 0) hroot (2 * T) B (by linarith)
  dsimp only at hneg hneg2
  have hDm_fin : Dm < ∞ := by
    rw [hDm, rnField_moment_envelope_eq_chaos hrep b B (2 * T)]
    exact hneg.2.1
  have hDm1 : 1 ≤ Dm := by
    rw [hDm, rnField_moment_envelope_eq_chaos hrep b B (2 * T)]
    exact hneg.1
  have hD1 : 1 ≤ Dp := by
    rw [hDp, rnField_moment_envelope_eq_chaos hrep (2 * b) B (2 * T)]
    exact hneg2.1
  have hDmD : Dm ≤ Dp :=
    moment_envelope_le_double (fun r hr ω => Z ω (⟨(0, 0, r, 0), hr.1⟩, B)) hb0 hD1
  rw [hDw]
  clear_value Dm Dp
  -- the chart and the reciprocal field on it
  obtain ⟨e, he⟩ := exists_timeSpaceBox_kc_homeomorph T K B (by linarith) (by linarith)
    (by linarith)
  set f : Ω → ↥(timeSpaceBox T K ×ˢ Set.Icc (-B) B) → ℝ :=
    fun ω u => (Z ω (⟨u.1.1, u.2.1.1⟩, u.1.2))⁻¹ with hf
  let F : Ω → ↥(kolmogorovChentsovIndexSet 3 0) → ℝ := fun ω r => f ω (e r)
  have hv : Continuous fun r : ↥(kolmogorovChentsovIndexSet 3 0) => (e r).1 :=
    continuous_subtype_val.comp e.continuous
  have hΦ : Continuous (fun r : ↥(kolmogorovChentsovIndexSet 3 0) =>
      ((⟨(e r).1.1, (e r).2.1.1⟩ : ↥timeOrderedQuadruples), (e r).1.2)) :=
    (Continuous.subtype_mk (continuous_fst.comp hv) _).prodMk (continuous_snd.comp hv)
  have hFc : ∀ᵐ ω ∂P, Continuous (F ω) := by
    filter_upwards [hpos] with ω hω
    exact ((Z ω).continuous.comp hΦ).inv₀ fun r => (hω _ _ _ _ _ _).ne'
  have hFm : ∀ r, Measurable fun ω => F ω r := fun r =>
    ((ContinuousMap.measurable_eval _).comp hZ.1).inv
  set L : ℝ := (2 * T) ^ q * (2 * K) ^ q * (2 * B) ^ q with hL
  set Dn : ℝ := Dm.toReal ^ (2 * θ₂) with hDn
  set A : ℝ := Cm * Real.exp (Cm * B ^ 4 * T) * L * Dn with hA
  have hA0 : 0 ≤ A := by positivity
  -- the increment bound of the reciprocal in chart coordinates
  have hincF : ∀ r s : ↥(kolmogorovChentsovIndexSet 3 0),
      ∫⁻ ω, ENNReal.ofReal |F ω s - F ω r| ^ q ∂P ≤
        ENNReal.ofReal (A * ∑ i, |s.1 i - r.1 i| ^ τ i) := by
    intro r s
    have hcb := inv_chart_bound hW hZ hI hV hrep hpos hq0 hθ₁ hθ₂ hθ hCi hT hK hB
      (fun s₁ y₁ t₁ x₁ β₁ s₂ y₂ t₂ x₂ β₂ h₁ h₂ =>
        hinc Ω P W hW Z hZ T K B s₁ y₁ t₁ x₁ β₁ s₂ y₂ t₂ x₂ β₂ h₁ h₂ hT hK hB)
      hDm hDm_fin hDm1 le_rfl e he r s
    refine hcb.trans (le_of_eq ?_)
    congr 1
    rw [Fin.sum_univ_five]
    simp only [τ, Matrix.cons_val, A, Dn, L, Cm]
  -- Kolmogorov–Chentsov at the raised order
  have hKC := hk 0 ⟨le_rfl, one_pos⟩ Ω P F hFc hFm A hA0 hincF σ hσ
  have hcmp : ∀ ω, endpointInverseTemperatureHolderSeminorm α γ η (timeSpaceBox T K ×ˢ Set.Icc (-B) B) (f ω) ≤
      ⨆ (r : ↥(kolmogorovChentsovIndexSet 3 0)) (s : ↥(kolmogorovChentsovIndexSet 3 0)) (_ : r ≠ s),
        ENNReal.ofReal (|F ω s - F ω r| / ∑ i, |s.1 i - r.1 i| ^ σ i) := fun ω =>
    holderSYTXB_le_chart (by linarith) (by linarith) (by linarith) hα.1 hγ.1 hη.1 e he (f ω)
  have hr0 : 0 ≤ 2 * θ₂ * p / q := by positivity
  calc (∫⁻ ω, (endpointInverseTemperatureHolderSeminorm α γ η (timeSpaceBox T K ×ˢ Set.Icc (-B) B) (f ω)) ^ p ∂P)
      ≤ (∫⁻ ω, (endpointInverseTemperatureHolderSeminorm α γ η (timeSpaceBox T K ×ˢ Set.Icc (-B) B) (f ω)) ^ q ∂P)
          ^ (p / q) := lintegral_rpow_le_rpow_lintegral_rpow Ω P _ p q hp0 hpq
    _ ≤ (∫⁻ ω, (⨆ (r : ↥(kolmogorovChentsovIndexSet 3 0)) (s : ↥(kolmogorovChentsovIndexSet 3 0)) (_ : r ≠ s),
          ENNReal.ofReal (|F ω s - F ω r| / ∑ i, |s.1 i - r.1 i| ^ σ i)) ^ q ∂P) ^ (p / q) :=
        ENNReal.rpow_le_rpow (lintegral_mono fun ω => ENNReal.rpow_le_rpow (hcmp ω) hq0.le)
          hpq0
    _ ≤ (ENNReal.ofReal (A * Ck')) ^ (p / q) :=
        ENNReal.rpow_le_rpow (hKC.trans (ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_left (le_max_left _ _) hA0))) hpq0
    _ = ENNReal.ofReal ((Cm * Real.exp (Cm * B ^ 4 * T) * L * Ck') ^ (p / q)) *
          ENNReal.ofReal (Dm.toReal ^ (2 * θ₂ * p / q)) := by
        have hL0 : 0 ≤ L := by rw [hL]; positivity
        have hX0 : 0 ≤ Cm * Real.exp (Cm * B ^ 4 * T) * L * Ck' :=
          mul_nonneg (mul_nonneg (mul_nonneg hCm0 (Real.exp_nonneg _)) hL0) hCk'
        rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hA0 hCk') hpq0, hA, hDn,
          show Cm * Real.exp (Cm * B ^ 4 * T) * L * Dm.toReal ^ (2 * θ₂) * Ck' =
            (Cm * Real.exp (Cm * B ^ 4 * T) * L * Ck') * Dm.toReal ^ (2 * θ₂) by ring,
          Real.mul_rpow (x := Cm * Real.exp (Cm * B ^ 4 * T) * L * Ck')
            (y := Dm.toReal ^ (2 * θ₂)) hX0 (Real.rpow_nonneg ENNReal.toReal_nonneg _),
          ← Real.rpow_mul ENNReal.toReal_nonneg,
          ENNReal.ofReal_mul (Real.rpow_nonneg hX0 _)]
        congr 3
        ring
    _ ≤ ENNReal.ofReal ((Cm * Real.exp (Cm * B ^ 4 * T) * L * Ck') ^ (p / q)) *
          Dp ^ (2 * θ₂ * p / q) := by
        have hfac : ENNReal.ofReal (Dm.toReal ^ (2 * θ₂ * p / q)) ≤ Dp ^ (2 * θ₂ * p / q) := by
          rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hr0,
            ENNReal.ofReal_toReal hDm_fin.ne]
          exact ENNReal.rpow_le_rpow hDmD hr0
        exact mul_le_mul' (le_refl _) hfac
    _ ≤ _ := by
        refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
        rw [hL]
        refine (holder_moment_coefficient_le (by linarith) hq0 hCm0 hCk' hT hK hB).trans ?_
        set C₀ : ℝ := (Cm * Ck') ^ (p / q) * 8 ^ p * 24 + p / q * Cm + 1 with hC₀
        have hC₀0 : 0 ≤ C₀ := by positivity
        have hBθ : B ^ p ≤ B ^ (p / θ₁) :=
          Real.rpow_le_rpow_of_exponent_le hB (by rw [le_div_iff₀ hθ₁0]; nlinarith [hθ₁.2])
        have hTθ : T ^ (p / 4) ≤ T ^ (p / (4 * θ₁)) :=
          Real.rpow_le_rpow_of_exponent_le hT (by
            rw [div_le_div_iff₀ (by norm_num) (by positivity)]; nlinarith [hθ₁.2])
        have hx : C₀ * B ^ p * T ^ (p / 4) ≤ C₀ * B ^ (p / θ₁) * T ^ (p / (4 * θ₁)) := by
          have h := mul_le_mul hBθ hTθ (by positivity) (by positivity)
          calc C₀ * B ^ p * T ^ (p / 4) = C₀ * (B ^ p * T ^ (p / 4)) := by ring
            _ ≤ C₀ * (B ^ (p / θ₁) * T ^ (p / (4 * θ₁))) :=
                mul_le_mul_of_nonneg_left h hC₀0
            _ = _ := by ring
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hx) hC₀0) (by positivity)

end GreensCDRP
end
