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
import GreensCDRP.Continuity.RnFieldMomentFamily
import GreensCDRP.Continuity.RnFieldKCTransfer
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.Tactic

/-! # Fixed-temperature CDRP Hölder moments at the original order

The fixed-temperature chart and Kolmogorov–Chentsov argument of `prop:rncont`
retain the order-`p` envelope used in `cor:growth`. -/

@[expose] public section
namespace GreensCDRP.Continuity
open MeasureTheory
open scoped ENNReal
universe u

/-- The fixed-temperature Hölder moment keeps the order-`p` envelope and the
factor `|β|^p` (`prop:rncont`, `cor:growth`). -/
theorem fixed_moment_le (p σ : ℝ) (hp : 70 < p)
    (hσ : σ ∈ Set.Ioo 0 (1 / 14 - 5 / p)) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ), IsWhiteNoise P W →
      ∀ Z : Ω → C(↥timeOrderedQuadruples × ℝ, ℝ), IsNormalizedGreenField P W Z →
      ∀ T K β : ℝ, 1 < T → 1 < K →
        (∫⁻ ω, (endpointHolderSeminorm σ σ (timeSpaceBox T K)
            (fun a => Z ω (⟨a.1, a.2.1⟩, β))) ^ p ∂P) ≤
          ENNReal.ofReal (C * |β| ^ p * (T * K) ^ (5 * p / 2)) *
            ⨆ (r : ℝ) (hr : r ∈ Set.Icc 0 (2 * T)),
              ∫⁻ ω, momentWeight p (Z ω (⟨(0, 0, r, 0), hr.1⟩, β)) ∂P := by
  have hp0 : 0 < p := by linarith
  obtain ⟨Ci, hCi, hinc⟩ := isRnField_coordinate_fixed_increment_moment_le.{u} p (by linarith)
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
  refine ⟨Ci * Ck' * 2 ^ p + 1, by positivity, ?_⟩
  intro Ω _ P _ W hW Z hZ T K β hT hK
  have hT1 : 1 ≤ T := hT.le
  have hK1 : 1 ≤ K := hK.le
  set D : ℝ≥0∞ := ⨆ (r : ℝ) (hr : r ∈ Set.Icc 0 (2 * T)),
    ∫⁻ ω, ENNReal.ofReal |Z ω (⟨(0, 0, r, 0), hr.1⟩, β)| ^ p ∂P with hD
  have hDw : (⨆ (r : ℝ) (hr : r ∈ Set.Icc 0 (2 * T)),
      ∫⁻ ω, momentWeight p (Z ω (⟨(0, 0, r, 0), hr.1⟩, β)) ∂P) = D :=
    iSup_congr fun _ => iSup_congr fun _ => lintegral_congr fun _ => momentWeight_of_pos hp0 _
  rw [hDw]
  -- the trivial case: an infinite moment factor at a nonzero temperature
  by_cases hDβ : D = ⊤ ∧ β ≠ 0
  · obtain ⟨hDt, hβ⟩ := hDβ
    have hpos : 0 < (Ci * Ck' * 2 ^ p + 1) * |β| ^ p * (T * K) ^ (5 * p / 2) := by
      have : 0 < |β| := abs_pos.mpr hβ
      positivity
    rw [hDt, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hpos).ne']
    exact le_top
  have hDβ' : D ≠ ⊤ ∨ β = 0 := by tauto
  obtain ⟨e, he⟩ := exists_timeSpaceBox_fixed_kc_homeomorph T K (by linarith) (by linarith)
  set f : Ω → ↥(timeSpaceBox T K) → ℝ := fun ω a => Z ω (⟨a.1, a.2.1⟩, β) with hf
  let F : Ω → ↥(kolmogorovChentsovIndexSet 2 0) → ℝ := fun ω r => f ω (e r)
  have hFc : ∀ ω, Continuous (F ω) := by
    intro ω
    have hv : Continuous fun r : ↥(kolmogorovChentsovIndexSet 2 0) => (e r).1 :=
      continuous_subtype_val.comp e.continuous
    have hΦ : Continuous (fun r : ↥(kolmogorovChentsovIndexSet 2 0) =>
        ((⟨(e r).1, (e r).2.1⟩ : ↥timeOrderedQuadruples), β)) :=
      (Continuous.subtype_mk hv _).prodMk continuous_const
    exact (Z ω).continuous.comp hΦ
  have hFm : ∀ r, Measurable fun ω => F ω r := fun r =>
    (ContinuousMap.measurable_eval _).comp hZ.1
  set L : ℝ := 2 ^ p * T ^ (2 * p) * K ^ p with hL
  set A : ℝ := Ci * |β| ^ p * L * D.toReal with hA
  have hA0 : 0 ≤ A := by positivity
  -- Apply the fixed-temperature coordinate increment bound at order `p`.
  have hincF : ∀ r s : ↥(kolmogorovChentsovIndexSet 2 0),
      ∫⁻ ω, ENNReal.ofReal |F ω s - F ω r| ^ p ∂P ≤
        ENNReal.ofReal (A * ∑ i, |s.1 i - r.1 i| ^ τ i) := by
    intro r s
    obtain ⟨hos, hss, hts, hys, hxs⟩ := (e s).2
    obtain ⟨hor, hsr, htr, hyr, hxr⟩ := (e r).2
    have key : ∫⁻ ω, ENNReal.ofReal |F ω s - F ω r| ^ p ∂P ≤
        ENNReal.ofReal (Ci * |β| ^ p * (T ^ (7 * p / 4) * K ^ p *
          (|(e s).1.1 - (e r).1.1| ^ (p / 14) + |(e s).1.2.2.1 - (e r).1.2.2.1| ^ (p / 14)) +
          |(e s).1.2.1 - (e r).1.2.1| ^ (p / 2) + |(e s).1.2.2.2 - (e r).1.2.2.2| ^ (p / 2))) *
            D :=
      hinc Ω P W hW Z hZ T K β (e s).1.1 (e s).1.2.1 (e s).1.2.2.1 (e s).1.2.2.2 (e r).1.1
        (e r).1.2.1 (e r).1.2.2.1 (e r).1.2.2.2 hos hor hT1 hK1 (abs_le.mpr hss)
        (abs_le.mpr hts) (abs_le.mpr hsr) (abs_le.mpr htr) (abs_le.mpr hys) (abs_le.mpr hxs)
        (abs_le.mpr hyr) (abs_le.mpr hxr)
    have ds : (e s).1.1 - (e r).1.1 = 2 * T * (s.1 2 - r.1 2) := by
      rw [he s, he r]; ring
    have dy : (e s).1.2.1 - (e r).1.2.1 = 2 * K * (s.1 0 - r.1 0) := by
      rw [he s, he r]; ring
    have dt : (e s).1.2.2.1 - (e r).1.2.2.1 = 2 * T * (s.1 3 - r.1 3) := by
      rw [he s, he r]; ring
    have dx : (e s).1.2.2.2 - (e r).1.2.2.2 = 2 * K * (s.1 1 - r.1 1) := by
      rw [he s, he r]; ring
    rw [ds, dy, dt, dx, chart_abs_scale_rpow (by positivity), chart_abs_scale_rpow (by positivity),
      chart_abs_scale_rpow (by positivity), chart_abs_scale_rpow (by positivity)] at key
    have hreal : Ci * |β| ^ p * (T ^ (7 * p / 4) * K ^ p * ((2 * T) ^ (p / 14) *
          |s.1 2 - r.1 2| ^ (p / 14) + (2 * T) ^ (p / 14) * |s.1 3 - r.1 3| ^ (p / 14)) +
          (2 * K) ^ (p / 2) * |s.1 0 - r.1 0| ^ (p / 2) +
          (2 * K) ^ (p / 2) * |s.1 1 - r.1 1| ^ (p / 2)) ≤
        Ci * |β| ^ p * L * ∑ i, |s.1 i - r.1 i| ^ τ i := by
      rw [Fin.sum_univ_four]
      simp only [τ, Matrix.cons_val]
      have hT0 : 0 ≤ T := by linarith
      have hK0 : 0 ≤ K := by linarith
      have l1 : T ^ (7 * p / 4) * K ^ p * (2 * T) ^ (p / 14) ≤ L := by
        rw [Real.mul_rpow (by norm_num) hT0, hL]
        have a1 : (2 : ℝ) ^ (p / 14) ≤ 2 ^ p :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        have a2 : T ^ (7 * p / 4) * T ^ (p / 14) ≤ T ^ (2 * p) := by
          rw [← Real.rpow_add (by linarith)]
          exact Real.rpow_le_rpow_of_exponent_le hT1 (by linarith)
        calc T ^ (7 * p / 4) * K ^ p * (2 ^ (p / 14) * T ^ (p / 14))
            = 2 ^ (p / 14) * (T ^ (7 * p / 4) * T ^ (p / 14)) * K ^ p := by ring
          _ ≤ 2 ^ p * T ^ (2 * p) * K ^ p :=
            mul_le_mul_of_nonneg_right (mul_le_mul a1 a2 (by positivity) (by positivity))
              (by positivity)
      have l2 : (2 * K) ^ (p / 2) ≤ L := by
        rw [Real.mul_rpow (by norm_num) hK0, hL]
        have a1 : (2 : ℝ) ^ (p / 2) ≤ 2 ^ p :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        have a2 : K ^ (p / 2) ≤ K ^ p := Real.rpow_le_rpow_of_exponent_le hK1 (by linarith)
        have a3 : 1 ≤ T ^ (2 * p) := Real.one_le_rpow hT1 (by positivity)
        calc 2 ^ (p / 2) * K ^ (p / 2) ≤ 2 ^ p * 1 * K ^ p :=
              by rw [mul_one]; exact mul_le_mul a1 a2 (by positivity) (by positivity)
          _ ≤ 2 ^ p * T ^ (2 * p) * K ^ p := by gcongr
      have n0 : 0 ≤ |s.1 0 - r.1 0| ^ (p / 2) := by positivity
      have n1 : 0 ≤ |s.1 1 - r.1 1| ^ (p / 2) := by positivity
      have n2 : 0 ≤ |s.1 2 - r.1 2| ^ (p / 14) := by positivity
      have n3 : 0 ≤ |s.1 3 - r.1 3| ^ (p / 14) := by positivity
      have m2 := mul_le_mul_of_nonneg_right l1 n2
      have m3 := mul_le_mul_of_nonneg_right l1 n3
      have m0 := mul_le_mul_of_nonneg_right l2 n0
      have m1 := mul_le_mul_of_nonneg_right l2 n1
      have hin : T ^ (7 * p / 4) * K ^ p * ((2 * T) ^ (p / 14) * |s.1 2 - r.1 2| ^ (p / 14) +
            (2 * T) ^ (p / 14) * |s.1 3 - r.1 3| ^ (p / 14)) +
          (2 * K) ^ (p / 2) * |s.1 0 - r.1 0| ^ (p / 2) +
          (2 * K) ^ (p / 2) * |s.1 1 - r.1 1| ^ (p / 2) ≤
          L * (|s.1 0 - r.1 0| ^ (p / 2) + |s.1 1 - r.1 1| ^ (p / 2) +
            |s.1 2 - r.1 2| ^ (p / 14) + |s.1 3 - r.1 3| ^ (p / 14)) := by
        linarith
      calc Ci * |β| ^ p * (T ^ (7 * p / 4) * K ^ p * ((2 * T) ^ (p / 14) *
            |s.1 2 - r.1 2| ^ (p / 14) + (2 * T) ^ (p / 14) * |s.1 3 - r.1 3| ^ (p / 14)) +
            (2 * K) ^ (p / 2) * |s.1 0 - r.1 0| ^ (p / 2) +
            (2 * K) ^ (p / 2) * |s.1 1 - r.1 1| ^ (p / 2))
          ≤ Ci * |β| ^ p * (L * (|s.1 0 - r.1 0| ^ (p / 2) + |s.1 1 - r.1 1| ^ (p / 2) +
            |s.1 2 - r.1 2| ^ (p / 14) + |s.1 3 - r.1 3| ^ (p / 14))) :=
            mul_le_mul_of_nonneg_left hin (by positivity)
        _ = _ := by ring
    have hX0 : 0 ≤ Ci * |β| ^ p * L * ∑ i, |s.1 i - r.1 i| ^ τ i := by positivity
    have hor0 : D ≠ ⊤ ∨ Ci * |β| ^ p * L * ∑ i, |s.1 i - r.1 i| ^ τ i = 0 := by
      rcases hDβ' with hD | hβ
      · exact Or.inl hD
      · right
        rw [hβ, abs_zero, Real.zero_rpow hp0.ne']
        ring
    have hmul : ENNReal.ofReal (Ci * |β| ^ p * L * ∑ i, |s.1 i - r.1 i| ^ τ i) * D ≤
        ENNReal.ofReal ((Ci * |β| ^ p * L * ∑ i, |s.1 i - r.1 i| ^ τ i) * D.toReal) := by
      rcases hor0 with hD | hX
      · rw [ENNReal.ofReal_mul hX0, ENNReal.ofReal_toReal hD]
      · rw [hX, ENNReal.ofReal_zero, zero_mul]
        exact zero_le
    refine key.trans ((mul_le_mul' (ENNReal.ofReal_le_ofReal hreal) le_rfl).trans
      (hmul.trans (le_of_eq ?_)))
    congr 1
    rw [hA]
    ring
  -- Kolmogorov–Chentsov at order `p`
  have hKC := hk 0 ⟨le_rfl, one_pos⟩ Ω P F (ae_of_all _ hFc) hFm A hA0 hincF σv hσv
  have hcmp : ∀ ω, endpointHolderSeminorm σ σ (timeSpaceBox T K) (f ω) ≤
      ⨆ (r : ↥(kolmogorovChentsovIndexSet 2 0)) (s : ↥(kolmogorovChentsovIndexSet 2 0)) (_ : r ≠ s),
        ENNReal.ofReal (|F ω s - F ω r| / ∑ i, |s.1 i - r.1 i| ^ σv i) := fun ω =>
    holderSYTX_le_chart (by linarith) (by linarith) hσ.1 hσ.1 e he (f ω)
  have hTK : T ^ (2 * p) * K ^ p ≤ (T * K) ^ (5 * p / 2) := by
    rw [Real.mul_rpow (by linarith) (by linarith)]
    exact mul_le_mul (Real.rpow_le_rpow_of_exponent_le hT1 (by linarith))
      (Real.rpow_le_rpow_of_exponent_le hK1 (by linarith)) (by positivity) (by positivity)
  calc (∫⁻ ω, (endpointHolderSeminorm σ σ (timeSpaceBox T K) (f ω)) ^ p ∂P)
      ≤ ∫⁻ ω, (⨆ (r : ↥(kolmogorovChentsovIndexSet 2 0)) (s : ↥(kolmogorovChentsovIndexSet 2 0)) (_ : r ≠ s),
          ENNReal.ofReal (|F ω s - F ω r| / ∑ i, |s.1 i - r.1 i| ^ σv i)) ^ p ∂P :=
        lintegral_mono fun ω => ENNReal.rpow_le_rpow (hcmp ω) hp0.le
    _ ≤ ENNReal.ofReal (A * Ck') :=
        hKC.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (le_max_left _ _) hA0))
    _ = ENNReal.ofReal (Ci * |β| ^ p * L * Ck') * ENNReal.ofReal D.toReal := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [hA]
        ring
    _ ≤ ENNReal.ofReal ((Ci * Ck' * 2 ^ p + 1) * |β| ^ p * (T * K) ^ (5 * p / 2)) * D := by
        refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) ENNReal.ofReal_toReal_le
        calc Ci * |β| ^ p * L * Ck'
            = (Ci * Ck' * 2 ^ p) * |β| ^ p * (T ^ (2 * p) * K ^ p) := by rw [hL]; ring
          _ ≤ (Ci * Ck' * 2 ^ p + 1) * |β| ^ p * (T * K) ^ (5 * p / 2) :=
            mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) hTK
              (by positivity) (by positivity)

end GreensCDRP.Continuity
end
