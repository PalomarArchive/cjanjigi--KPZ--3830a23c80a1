module

public import GreensCDRP.Frozen.Assumptions.EndpointInverseTemperatureHolderSeminorm
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Frozen.Assumptions.TimeSpaceGapBox
public import GreensCDRP.Frozen.Assumptions.WhiteNoise
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

import GreensCDRP.Continuity.RnFieldCoordinateIncrements
import GreensCDRP.Continuity.RnFieldChartComparison
import GreensCDRP.Continuity.RnFieldChartBounds
import GreensCDRP.Continuity.RnFieldLowerJensen
import GreensCDRP.Continuity.RnFieldKCTransfer
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.Tactic

/-! # Joint positive Hölder moments on CDRP gap boxes

The proof of `eq:rnHoldergapb` in `prop:rncont` follows the five-coordinate gap chart
(`eq:fcases`), coordinate increments, anisotropic Kolmogorov–Chentsov (E7)
at the raised order `q = 33p/5` (D2), seminorm comparison, and Jensen. -/

open MeasureTheory
open scoped ENNReal

@[expose] public section
namespace GreensCDRP
universe u

/-- In `eq:rnHoldergapb` (`prop:rncont`), Jensen changes the gap factor
`δ^{-3q/2}` to `δ^{-3p/2}`. -/
private lemma holder_moment_coefficient_le_gap {p q Ci Ck T K B δ : ℝ} (hp : 4 ≤ p) (hq : 0 < q) (hCi : 0 ≤ Ci)
    (hCk : 0 ≤ Ck) (hT : 1 ≤ T) (hK : 1 ≤ K) (hB : 1 ≤ B) (hδ : 0 < δ) :
    (Ci * Real.exp (Ci * B ^ 4 * T) * δ ^ (-3 * q / 2) *
        ((2 * T) ^ q * (2 * K) ^ q * (2 * B) ^ q) * Ck) ^ (p / q) ≤
      ((Ci * Ck) ^ (p / q) * 8 ^ p * 24 + p / q * Ci + 1) *
        Real.exp (((Ci * Ck) ^ (p / q) * 8 ^ p * 24 + p / q * Ci + 1) * B ^ p * T ^ (p / 4)) *
          K ^ p * δ ^ (-3 * p / 2) := by
  -- Separate the gap power before applying the shared coefficient estimate.
  rw [show Ci * Real.exp (Ci * B ^ 4 * T) * δ ^ (-3 * q / 2) *
        ((2 * T) ^ q * (2 * K) ^ q * (2 * B) ^ q) * Ck =
      (Ci * Real.exp (Ci * B ^ 4 * T) * ((2 * T) ^ q * (2 * K) ^ q * (2 * B) ^ q) * Ck) *
        δ ^ (-3 * q / 2) by ring,
    Real.mul_rpow (x := Ci * Real.exp (Ci * B ^ 4 * T) *
      ((2 * T) ^ q * (2 * K) ^ q * (2 * B) ^ q) * Ck) (y := δ ^ (-3 * q / 2))
      (by positivity) (by positivity),
    ← Real.rpow_mul hδ.le, show -3 * q / 2 * (p / q) = -3 * p / 2 by field_simp]
  exact mul_le_mul_of_nonneg_right (holder_moment_coefficient_le hp hq hCi hCk hT hK hB) (by positivity)

/-- The joint CDRP Hölder seminorm on a gap box has the moment bound of
`eq:rnHoldergapb` (`prop:rncont`), with the raised moment order of D2. -/
theorem isRnField_holder_gap_moment_le :
    ∀ p α γ η : ℝ, 70 < p → α ∈ Set.Ioo 0 (1 / 4 - 5 / p) →
      γ ∈ Set.Ioo 0 (1 / 2 - 5 / p) → η ∈ Set.Ioo 0 (1 - 5 / p) →
      ∃ C : ℝ, 0 < C ∧
        ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ), IsWhiteNoise P W →
        ∀ Z : Ω → C(↥timeOrderedQuadruples × ℝ, ℝ), IsNormalizedGreenField P W Z →
        ∀ T K B δ : ℝ, 1 ≤ T → 1 ≤ K → 1 ≤ B → δ ∈ Set.Ioo 0 1 →
          (∫⁻ ω, (endpointInverseTemperatureHolderSeminorm α γ η (timeSpaceGapBox T K δ ×ˢ Set.Icc (-B) B)
            (fun q => Z ω (⟨q.1.1, le_of_lt
              (show q.1.1.1 < q.1.1.2.2.1 from q.2.1.1)⟩, q.1.2))) ^ p ∂P) ≤
            ENNReal.ofReal (C * Real.exp (C * B ^ p * T ^ (p / 4)) *
              K ^ p * δ ^ (-3 * p / 2)) := by
  intro p α γ η hp hα hγ hη
  have hp0 : 0 < p := by linarith
  have h5p : 0 < 5 / p := by positivity
  -- the raised order of D2
  set q : ℝ := 33 / 5 * p with hq_def
  have hq0 : 0 < q := by positivity
  have hpq : p ≤ q := by rw [hq_def]; linarith
  have h13 : 13 / q ≤ 5 / p := by
    rw [hq_def, div_le_div_iff₀ (by positivity) hp0]; linarith
  obtain ⟨Ci, hCi, hinc⟩ := isRnField_coordinate_gap_increment_moment_le.{u} q
    (by rw [hq_def]; linarith)
  -- the orders `τ` of the chart increments (space, space, temperature, time, time)
  let τ : Fin 5 → ℝ := ![q / 2, q / 2, q, q / 4, q / 4]
  have hτ : ∀ i, ((3 + 2 : ℕ) : ℝ) < τ i := by
    intro i
    fin_cases i <;> simp [τ] <;> rw [hq_def] <;> linarith
  obtain ⟨Ck, hk⟩ := kc_continuous_holder_moment_le.{u} 3 τ q hτ hq0
  -- the Hölder exponents in chart order
  let σ : Fin 5 → ℝ := ![γ, γ, η, α, α]
  have hsum : ∑ j, (τ j)⁻¹ = 13 / q := by
    simp only [τ, Fin.sum_univ_five, Matrix.cons_val]
    field_simp
    ring
  have hσ : ∀ i, σ i ∈ Set.Ioo 0 (τ i * (1 - ∑ j, (τ j)⁻¹) / q) := by
    rw [hsum]
    have e2 : q / 2 * (1 - 13 / q) / q = (1 - 13 / q) / 2 := by field_simp
    have e1 : q * (1 - 13 / q) / q = 1 - 13 / q := by field_simp
    have e4 : q / 4 * (1 - 13 / q) / q = (1 - 13 / q) / 4 := by field_simp
    intro i
    fin_cases i
    · simp only [σ, τ, Fin.zero_eta, Matrix.cons_val, e2]
      exact ⟨hγ.1, by linarith [hγ.2]⟩
    · simp only [σ, τ, Fin.mk_one, Matrix.cons_val, e2]
      exact ⟨hγ.1, by linarith [hγ.2]⟩
    · simp only [σ, τ, Fin.reduceFinMk, Matrix.cons_val, e1]
      exact ⟨hη.1, by linarith [hη.2]⟩
    · simp only [σ, τ, Fin.reduceFinMk, Matrix.cons_val, e4]
      exact ⟨hα.1, by linarith [hα.2]⟩
    · simp only [σ, τ, Fin.reduceFinMk, Matrix.cons_val, e4]
      exact ⟨hα.1, by linarith [hα.2]⟩
  set Ck' : ℝ := max (Ck σ) 0
  have hCk' : 0 ≤ Ck' := le_max_right _ _
  refine ⟨(Ci * Ck') ^ (p / q) * 8 ^ p * 24 + p / q * Ci + 1, by positivity, ?_⟩
  intro Ω _ P _ W hW Z hZ T K B δ hT hK hB hδ
  have hδ0 : 0 < δ := hδ.1
  obtain ⟨e, he⟩ := exists_timeSpaceGapBox_kc_homeomorph T K B δ (by linarith) (by linarith)
    (by linarith) hδ0
  set f : Ω → ↥(timeSpaceGapBox T K δ ×ˢ Set.Icc (-B) B) → ℝ :=
    fun ω q => Z ω (⟨q.1.1, le_of_lt (show q.1.1.1 < q.1.1.2.2.1 from q.2.1.1)⟩, q.1.2)
    with hf
  let F : Ω → ↥(kolmogorovChentsovIndexSet 3 (δ / (2 * T))) → ℝ := fun ω r => f ω (e r)
  have hFc : ∀ ω, Continuous (F ω) := by
    intro ω
    have hv : Continuous fun r : ↥(kolmogorovChentsovIndexSet 3 (δ / (2 * T))) => (e r).1 :=
      continuous_subtype_val.comp e.continuous
    have hΦ : Continuous (fun r : ↥(kolmogorovChentsovIndexSet 3 (δ / (2 * T))) =>
        ((⟨(e r).1.1, le_of_lt (show (e r).1.1.1 < (e r).1.1.2.2.1 from (e r).2.1.1)⟩ :
          ↥timeOrderedQuadruples), (e r).1.2)) :=
      (Continuous.subtype_mk (continuous_fst.comp hv) _).prodMk (continuous_snd.comp hv)
    exact (Z ω).continuous.comp hΦ
  have hFm : ∀ r, Measurable fun ω => F ω r := fun r =>
    (ContinuousMap.measurable_eval _).comp hZ.1
  set L : ℝ := (2 * T) ^ q * (2 * K) ^ q * (2 * B) ^ q with hL
  set A : ℝ := Ci * Real.exp (Ci * B ^ 4 * T) * δ ^ (-3 * q / 2) * L with hA
  have hA0 : 0 ≤ A := by positivity
  have hΔ1 : 1 ≤ δ ^ (-3 * q / 2) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hδ0 hδ.2.le (by linarith)
  -- the gap increment bound in chart coordinates
  have hincF : ∀ r s : ↥(kolmogorovChentsovIndexSet 3 (δ / (2 * T))),
      ∫⁻ ω, ENNReal.ofReal |F ω s - F ω r| ^ q ∂P ≤
        ENNReal.ofReal (A * ∑ i, |s.1 i - r.1 i| ^ τ i) := by
    intro r s
    obtain ⟨⟨hos, hss, hts, hys, hxs, hgs⟩, hbs⟩ := (e s).2
    obtain ⟨⟨hor, hsr, htr, hyr, hxr, hgr⟩, hbr⟩ := (e r).2
    have key := hinc Ω P W hW Z hZ T K B (e s).1.1.1 (e s).1.1.2.1 (e s).1.1.2.2.1
      (e s).1.1.2.2.2 (e s).1.2 (e r).1.1.1 (e r).1.1.2.1 (e r).1.1.2.2.1 (e r).1.1.2.2.2
      (e r).1.2 (le_of_lt hos) (le_of_lt hor) hT hK hB (abs_le.mpr hss) (abs_le.mpr hts)
      (abs_le.mpr hsr) (abs_le.mpr htr) (abs_le.mpr hys) (abs_le.mpr hxs) (abs_le.mpr hyr)
      (abs_le.mpr hxr) (abs_le.mpr hbs) (abs_le.mpr hbr) δ hδ hgs hgr
    refine key.trans (ENNReal.ofReal_le_ofReal ?_)
    have ds : (e s).1.1.1 - (e r).1.1.1 = 2 * T * (s.1 3 - r.1 3) := by
      rw [(he s).1, (he r).1]; ring
    have dy : (e s).1.1.2.1 - (e r).1.1.2.1 = 2 * K * (s.1 0 - r.1 0) := by
      rw [(he s).1, (he r).1]; ring
    have dt : (e s).1.1.2.2.1 - (e r).1.1.2.2.1 = 2 * T * (s.1 4 - r.1 4) := by
      rw [(he s).1, (he r).1]; ring
    have dx : (e s).1.1.2.2.2 - (e r).1.1.2.2.2 = 2 * K * (s.1 1 - r.1 1) := by
      rw [(he s).1, (he r).1]; ring
    have db : (e s).1.2 - (e r).1.2 = 2 * B * (s.1 2 - r.1 2) := by
      rw [(he s).2, (he r).2]; ring
    rw [ds, dy, dt, dx, db, chart_abs_scale_rpow (by positivity), chart_abs_scale_rpow (by positivity),
      chart_abs_scale_rpow (by positivity), chart_abs_scale_rpow (by positivity),
      chart_abs_scale_rpow (by positivity)]
    rw [Fin.sum_univ_five]
    simp only [τ, Matrix.cons_val]
    have hT2 : 1 ≤ 2 * T := by linarith
    have hK2 : 1 ≤ 2 * K := by linarith
    have hB2 : 1 ≤ 2 * B := by linarith
    have l1 : K ^ q * (2 * T) ^ (q / 4) ≤ L := by
      have a1 : (2 * T) ^ (q / 4) ≤ (2 * T) ^ q :=
        Real.rpow_le_rpow_of_exponent_le hT2 (by linarith)
      have a2 : K ^ q ≤ (2 * K) ^ q := Real.rpow_le_rpow (by linarith) (by linarith) hq0.le
      have a3 : 1 ≤ (2 * B) ^ q := Real.one_le_rpow hB2 hq0.le
      calc K ^ q * (2 * T) ^ (q / 4) ≤ (2 * K) ^ q * (2 * T) ^ q :=
            mul_le_mul a2 a1 (by positivity) (by positivity)
        _ = (2 * T) ^ q * (2 * K) ^ q * 1 := by ring
        _ ≤ L := mul_le_mul_of_nonneg_left a3 (by positivity)
    have l2 : (2 * K) ^ (q / 2) ≤ L := by
      have a1 : (2 * K) ^ (q / 2) ≤ (2 * K) ^ q :=
        Real.rpow_le_rpow_of_exponent_le hK2 (by linarith)
      have a2 : 1 ≤ (2 * T) ^ q := Real.one_le_rpow hT2 hq0.le
      have a3 : 1 ≤ (2 * B) ^ q := Real.one_le_rpow hB2 hq0.le
      calc (2 * K) ^ (q / 2) ≤ 1 * (2 * K) ^ q * 1 := by rw [one_mul, mul_one]; exact a1
        _ ≤ L := by
          rw [hL]
          exact mul_le_mul (mul_le_mul_of_nonneg_right a2 (by positivity)) a3 (by norm_num)
            (by positivity)
    have l3 : (2 * B) ^ q ≤ L := by
      have a2 : 1 ≤ (2 * T) ^ q := Real.one_le_rpow hT2 hq0.le
      have a3 : 1 ≤ (2 * K) ^ q := Real.one_le_rpow hK2 hq0.le
      calc (2 * B) ^ q = 1 * 1 * (2 * B) ^ q := by ring
        _ ≤ L := by
          rw [hL]
          exact mul_le_mul_of_nonneg_right (mul_le_mul a2 a3 (by norm_num) (by positivity))
            (by positivity)
    have n0 : 0 ≤ |s.1 0 - r.1 0| ^ (q / 2) := by positivity
    have n1 : 0 ≤ |s.1 1 - r.1 1| ^ (q / 2) := by positivity
    have n2 : 0 ≤ |s.1 2 - r.1 2| ^ q := by positivity
    have n3 : 0 ≤ |s.1 3 - r.1 3| ^ (q / 4) := by positivity
    have n4 : 0 ≤ |s.1 4 - r.1 4| ^ (q / 4) := by positivity
    set Δ : ℝ := δ ^ (-3 * q / 2) with hΔ
    have hΔ0 : 0 ≤ Δ := by linarith
    have m3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right l1 n3) hΔ0
    have m4 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right l1 n4) hΔ0
    have m0 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right l2 n0) hΔ0
    have m1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right l2 n1) hΔ0
    have m2 := mul_le_mul_of_nonneg_right l3 n2
    have m2' : L * |s.1 2 - r.1 2| ^ q ≤ Δ * (L * |s.1 2 - r.1 2| ^ q) :=
      le_mul_of_one_le_left (by positivity) hΔ1
    have hin : Δ * (K ^ q * ((2 * T) ^ (q / 4) * |s.1 3 - r.1 3| ^ (q / 4) +
          (2 * T) ^ (q / 4) * |s.1 4 - r.1 4| ^ (q / 4)) +
        (2 * K) ^ (q / 2) * |s.1 0 - r.1 0| ^ (q / 2) +
        (2 * K) ^ (q / 2) * |s.1 1 - r.1 1| ^ (q / 2)) + (2 * B) ^ q * |s.1 2 - r.1 2| ^ q ≤
        Δ * L * (|s.1 0 - r.1 0| ^ (q / 2) + |s.1 1 - r.1 1| ^ (q / 2) + |s.1 2 - r.1 2| ^ q +
          |s.1 3 - r.1 3| ^ (q / 4) + |s.1 4 - r.1 4| ^ (q / 4)) := by
      linarith
    calc Ci * Real.exp (Ci * B ^ 4 * T) * (Δ * (K ^ q * ((2 * T) ^ (q / 4) *
          |s.1 3 - r.1 3| ^ (q / 4) + (2 * T) ^ (q / 4) * |s.1 4 - r.1 4| ^ (q / 4)) +
          (2 * K) ^ (q / 2) * |s.1 0 - r.1 0| ^ (q / 2) +
          (2 * K) ^ (q / 2) * |s.1 1 - r.1 1| ^ (q / 2)) + (2 * B) ^ q * |s.1 2 - r.1 2| ^ q)
        ≤ Ci * Real.exp (Ci * B ^ 4 * T) * (Δ * L * (|s.1 0 - r.1 0| ^ (q / 2) +
          |s.1 1 - r.1 1| ^ (q / 2) + |s.1 2 - r.1 2| ^ q +
          |s.1 3 - r.1 3| ^ (q / 4) + |s.1 4 - r.1 4| ^ (q / 4))) :=
          mul_le_mul_of_nonneg_left hin (by positivity)
      _ = _ := by rw [hA]; ring
  -- Kolmogorov–Chentsov at the raised order, on the index set with gap `δ/(2T)`
  have hδT : δ / (2 * T) ∈ Set.Ico (0 : ℝ) 1 :=
    ⟨by positivity, (div_lt_one (by linarith)).mpr (by linarith [hδ.2])⟩
  have hKC := hk (δ / (2 * T)) hδT Ω P F (ae_of_all _ hFc) hFm A hA0 hincF σ hσ
  -- the seminorm on the gap box is at most the chart seminorm
  have hcmp : ∀ ω, endpointInverseTemperatureHolderSeminorm α γ η (timeSpaceGapBox T K δ ×ˢ Set.Icc (-B) B) (f ω) ≤
      ⨆ (r : ↥(kolmogorovChentsovIndexSet 3 (δ / (2 * T)))) (s : ↥(kolmogorovChentsovIndexSet 3 (δ / (2 * T)))) (_ : r ≠ s),
        ENNReal.ofReal (|F ω s - F ω r| / ∑ i, |s.1 i - r.1 i| ^ σ i) := fun ω =>
    holderSYTXB_le_chart (by linarith) (by linarith) (by linarith) hα.1 hγ.1 hη.1 e he (f ω)
  -- Jensen from `q` to `p`
  calc (∫⁻ ω, (endpointInverseTemperatureHolderSeminorm α γ η (timeSpaceGapBox T K δ ×ˢ Set.Icc (-B) B) (f ω)) ^ p ∂P)
      ≤ (∫⁻ ω, (endpointInverseTemperatureHolderSeminorm α γ η (timeSpaceGapBox T K δ ×ˢ Set.Icc (-B) B) (f ω)) ^ q ∂P)
          ^ (p / q) := lintegral_rpow_le_rpow_lintegral_rpow Ω P _ p q hp0 hpq
    _ ≤ (∫⁻ ω, (⨆ (r : ↥(kolmogorovChentsovIndexSet 3 (δ / (2 * T)))) (s : ↥(kolmogorovChentsovIndexSet 3 (δ / (2 * T))))
          (_ : r ≠ s), ENNReal.ofReal (|F ω s - F ω r| / ∑ i, |s.1 i - r.1 i| ^ σ i)) ^ q ∂P)
          ^ (p / q) := by
        gcongr with ω
        exact hcmp ω
    _ ≤ (ENNReal.ofReal (A * Ck')) ^ (p / q) := by
        gcongr
        refine hKC.trans (ENNReal.ofReal_le_ofReal ?_)
        exact mul_le_mul_of_nonneg_left (le_max_left _ _) hA0
    _ = ENNReal.ofReal ((A * Ck') ^ (p / q)) :=
        ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)
    _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        rw [hA, hL]
        exact holder_moment_coefficient_le_gap (by linarith) hq0 hCi.le hCk' hT hK hB hδ0

end GreensCDRP
end
