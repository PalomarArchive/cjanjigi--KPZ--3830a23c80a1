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

/-! # Joint reciprocal CDRP Hölder moments at the original order

The reciprocal argument of `prop:rncont` at order `p`, with weights
`(1/2, 1/4, 1/4)`, gives the joint display needed in `cor:growth`. -/

@[expose] public section
namespace GreensCDRP.Continuity
open MeasureTheory
open scoped ENNReal
universe u

/-- The joint reciprocal Hölder moment at order `p` has the negative factor
`D_{-8p,2T,2B}^{1/4}` (`prop:rncont`, `cor:growth`). -/
theorem joint_inv_moment_le (p σ : ℝ) (hp : 70 < p)
    (hσ : σ ∈ Set.Ioo 0 (1 / 14 - 5 / p)) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ), IsWhiteNoise P W →
      ∀ Z : Ω → C(↥timeOrderedQuadruples × ℝ, ℝ), IsNormalizedGreenField P W Z →
      ∀ T K B : ℝ, 1 < T → 1 < K → 1 < B →
        (∫⁻ ω, (endpointInverseTemperatureHolderSeminorm σ σ σ (timeSpaceBox T K ×ˢ Set.Icc (-B) B)
          (fun u => (Z ω (⟨u.1.1, u.2.1.1⟩, u.1.2))⁻¹)) ^ p ∂P) ≤
          ENNReal.ofReal (C * Real.exp (C * B ^ (2 * p) * T ^ (p / 2)) * K ^ (5 * p / 2)) *
            (⨆ (r : ℝ) (hr : r ∈ Set.Icc 0 (2 * T)),
              ∫⁻ ω, momentWeight (-8 * p) (Z ω (⟨(0, 0, r, 0), hr.1⟩, 2 * B)) ∂P) ^ (1 / 4 : ℝ) := by
  have hp0 : 0 < p := by linarith
  obtain ⟨θ₁, hθ₁d⟩ : ∃ θ₁ : ℝ, θ₁ = 1 / 2 := ⟨_, rfl⟩
  obtain ⟨θ₂, hθ₂d⟩ : ∃ θ₂ : ℝ, θ₂ = 1 / 4 := ⟨_, rfl⟩
  have hθ₁ : θ₁ ∈ Set.Ioo 0 1 := by rw [hθ₁d]; constructor <;> norm_num
  have hθ₂ : θ₂ ∈ Set.Ioo 0 1 := by rw [hθ₂d]; constructor <;> norm_num
  have hθ : θ₁ + 2 * θ₂ = 1 := by rw [hθ₁d, hθ₂d]; norm_num
  have hpθ₁ : p / θ₁ = 2 * p := by rw [hθ₁d]; ring
  obtain ⟨Ci, hCi, hinc⟩ :=
    isRnField_coordinate_increment_moment_le.{u} (p / θ₁) (by rw [hpθ₁]; linarith)
  -- the orders `τ` of the chart increments of the reciprocal (space, space, temperature, time)
  let τ : Fin 5 → ℝ := ![p / 2, p / 2, p, p / 14, p / 14]
  have hτ : ∀ i, ((3 + 2 : ℕ) : ℝ) < τ i := by
    intro i
    fin_cases i <;> simp [τ] <;> linarith
  obtain ⟨Ck, hk⟩ := kc_continuous_holder_moment_le.{u} 3 τ p hτ hp0
  let σv : Fin 5 → ℝ := ![σ, σ, σ, σ, σ]
  have hsum : ∑ j, (τ j)⁻¹ = 33 / p := by
    simp only [τ, Fin.sum_univ_five, Matrix.cons_val]
    field_simp
    ring
  have hσv : ∀ i, σv i ∈ Set.Ioo 0 (τ i * (1 - ∑ j, (τ j)⁻¹) / p) := by
    rw [hsum]
    have e2 : p / 2 * (1 - 33 / p) / p = (1 - 33 / p) / 2 := by field_simp
    have e1 : p * (1 - 33 / p) / p = 1 - 33 / p := by field_simp
    have e14 : p / 14 * (1 - 33 / p) / p = (1 - 33 / p) / 14 := by field_simp
    have r33 : 33 / p = 33 / 5 * (5 / p) := by ring
    have h5 : 0 < 5 / p := by positivity
    intro i
    fin_cases i
    · simp only [σv, τ, Fin.zero_eta, Matrix.cons_val, e2]
      exact ⟨hσ.1, by linarith [hσ.1, hσ.2]⟩
    · simp only [σv, τ, Fin.mk_one, Matrix.cons_val, e2]
      exact ⟨hσ.1, by linarith [hσ.1, hσ.2]⟩
    · simp only [σv, τ, Fin.reduceFinMk, Matrix.cons_val, e1]
      exact ⟨hσ.1, by linarith [hσ.1, hσ.2]⟩
    · simp only [σv, τ, Fin.reduceFinMk, Matrix.cons_val, e14]
      exact ⟨hσ.1, by linarith [hσ.1, hσ.2]⟩
    · simp only [σv, τ, Fin.reduceFinMk, Matrix.cons_val, e14]
      exact ⟨hσ.1, by linarith [hσ.1, hσ.2]⟩
  set Ck' : ℝ := max (Ck σv) 0
  have hCk' : 0 ≤ Ck' := le_max_right _ _
  set Cm : ℝ := Ci ^ θ₁ + Ci with hCm
  have hCm0 : 0 ≤ Cm := by positivity
  refine ⟨Cm * Ck' * 8 ^ p * 2 + Cm + 1, by positivity, ?_⟩
  intro Ω _ P _ W hW Z hZ T K B hT hK hB
  have hT1 : 1 ≤ T := hT.le
  have hK1 : 1 ≤ K := hK.le
  have hB1 : 1 ≤ B := hB.le
  set D8 : ℝ≥0∞ := ⨆ (r : ℝ) (hr : r ∈ Set.Icc 0 (2 * T)),
    ∫⁻ ω, momentWeight (-8 * p) (Z ω (⟨(0, 0, r, 0), hr.1⟩, 2 * B)) ∂P with hD8
  -- the trivial case: an infinite negative envelope
  by_cases hD8t : D8 = ⊤
  · have hpos : 0 < (Cm * Ck' * 8 ^ p * 2 + Cm + 1) *
        Real.exp ((Cm * Ck' * 8 ^ p * 2 + Cm + 1) * B ^ (2 * p) * T ^ (p / 2)) *
          K ^ (5 * p / 2) := by positivity
    rw [hD8t, ENNReal.top_rpow_of_pos (by norm_num),
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr hpos).ne']
    exact le_top
  -- the chaos representative, positivity, and the negative envelopes
  obtain ⟨I, hI, V, hV, hrep⟩ := IsNormalizedGreenField.exists_chaosFamily hZ
  have hpos := isRnField_ae_positive Ω P W hW Z hZ
  set b : ℝ := -p / θ₂ with hb
  have hb0 : b < 0 := by rw [hb]; exact div_neg_of_neg_of_pos (by linarith) hθ₂.1
  have hb8 : -8 * p = 2 * b := by rw [hb, hθ₂d]; ring
  set Dm : ℝ≥0∞ := ⨆ (r : ℝ) (hr : r ∈ Set.Icc 0 (2 * T)),
    ∫⁻ ω, momentWeight b (Z ω (⟨(0, 0, r, 0), hr.1⟩, 2 * B)) ∂P with hDm
  have hDmD8 : Dm ≤ D8 ^ ((1 : ℝ) / 2) :=
    moment_envelope_le_sqrt_double (fun r hr ω => Z ω (⟨(0, 0, r, 0), hr.1⟩, 2 * B)) hb0 hb8
  have hDm_fin : Dm < ⊤ :=
    lt_of_le_of_lt hDmD8 (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hD8t)
  have hDm1 : 1 ≤ Dm := IsNormalizedGreenField.one_le_moment_envelope hZ b (2 * T) (2 * B) (by linarith)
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
  set L : ℝ := (2 * T) ^ p * (2 * K) ^ p * (2 * B) ^ p with hL
  set Dn : ℝ := Dm.toReal ^ (2 * θ₂) with hDn
  set A : ℝ := Cm * Real.exp (Cm * B ^ 4 * T) * L * Dn with hA
  have hA0 : 0 ≤ A := by positivity
  -- the increment bound of the reciprocal in chart coordinates
  have hincF : ∀ r s : ↥(kolmogorovChentsovIndexSet 3 0),
      ∫⁻ ω, ENNReal.ofReal |F ω s - F ω r| ^ p ∂P ≤
        ENNReal.ofReal (A * ∑ i, |s.1 i - r.1 i| ^ τ i) := by
    intro r s
    have hcb := inv_chart_bound hW hZ hI hV hrep hpos hp0 hθ₁ hθ₂ hθ hCi hT1 hK1 hB1
      (fun s₁ y₁ t₁ x₁ β₁ s₂ y₂ t₂ x₂ β₂ h₁ h₂ =>
        hinc Ω P W hW Z hZ T K B s₁ y₁ t₁ x₁ β₁ s₂ y₂ t₂ x₂ β₂ h₁ h₂ hT1 hK1 hB1)
      hDm hDm_fin hDm1 (by linarith) e he r s
    refine hcb.trans (le_of_eq ?_)
    congr 1
    rw [Fin.sum_univ_five]
    simp only [τ, Matrix.cons_val, A, Dn, L, Cm]
  -- Kolmogorov–Chentsov at order `p`
  have hKC := hk 0 ⟨le_rfl, one_pos⟩ Ω P F hFc hFm A hA0 hincF σv hσv
  have hcmp : ∀ ω, endpointInverseTemperatureHolderSeminorm σ σ σ (timeSpaceBox T K ×ˢ Set.Icc (-B) B) (f ω) ≤
      ⨆ (r : ↥(kolmogorovChentsovIndexSet 3 0)) (s : ↥(kolmogorovChentsovIndexSet 3 0)) (_ : r ≠ s),
        ENNReal.ofReal (|F ω s - F ω r| / ∑ i, |s.1 i - r.1 i| ^ σv i) := fun ω =>
    holderSYTXB_le_chart (by linarith) (by linarith) (by linarith) hσ.1 hσ.1 hσ.1 e he (f ω)
  have hDnD8 : ENNReal.ofReal Dn ≤ D8 ^ (1 / 4 : ℝ) := by
    rw [hDn, ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by positivity),
      ENNReal.ofReal_toReal hDm_fin.ne]
    calc Dm ^ (2 * θ₂) ≤ (D8 ^ ((1 : ℝ) / 2)) ^ (2 * θ₂) :=
          ENNReal.rpow_le_rpow hDmD8 (by positivity)
      _ = D8 ^ (1 / 4 : ℝ) := by rw [← ENNReal.rpow_mul, hθ₂d]; norm_num
  calc (∫⁻ ω, (endpointInverseTemperatureHolderSeminorm σ σ σ (timeSpaceBox T K ×ˢ Set.Icc (-B) B) (f ω)) ^ p ∂P)
      ≤ ∫⁻ ω, (⨆ (r : ↥(kolmogorovChentsovIndexSet 3 0)) (s : ↥(kolmogorovChentsovIndexSet 3 0)) (_ : r ≠ s),
          ENNReal.ofReal (|F ω s - F ω r| / ∑ i, |s.1 i - r.1 i| ^ σv i)) ^ p ∂P :=
        lintegral_mono fun ω => ENNReal.rpow_le_rpow (hcmp ω) hp0.le
    _ ≤ ENNReal.ofReal (A * Ck') :=
        hKC.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (le_max_left _ _) hA0))
    _ = ENNReal.ofReal (Cm * Real.exp (Cm * B ^ 4 * T) * L * Ck') * ENNReal.ofReal Dn := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [hA]
        ring
    _ ≤ _ := by
        refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) hDnD8
        rw [hL]
        exact isotropic_moment_coefficient_le (by linarith) hCm0 hCk' hT1 hK1 hB1

end GreensCDRP.Continuity
end
