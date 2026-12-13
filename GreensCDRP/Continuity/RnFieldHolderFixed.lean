module

public import GreensCDRP.Frozen.Assumptions.EndpointHolderSeminorm
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Frozen.Assumptions.TimeSpaceBox
public import GreensCDRP.Frozen.Assumptions.WhiteNoise
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

import GreensCDRP.Continuity.RnFieldCoordinateIncrements
import GreensCDRP.Continuity.RnFieldChartComparison
import GreensCDRP.Continuity.RnFieldChartBounds
import GreensCDRP.Continuity.RnFieldLowerJensen
import GreensCDRP.Continuity.RnFieldKCTransfer
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.Tactic

/-! # Fixed-temperature positive Hölder moments for CDRP

The proof of `eq:rnHolder` in `prop:rncont` follows the four-coordinate chart
(`eq:fcases`), coordinate increments, anisotropic Kolmogorov–Chentsov (E7)
at the raised order `q ≥ 33p/5` (D2), seminorm comparison, and Jensen.
The moment envelope is taken at horizon `2T` (E13). -/

open MeasureTheory
open scoped ENNReal

@[expose] public section
namespace GreensCDRP
universe u

/-- At fixed temperature, the CDRP Hölder seminorm has the moment bound of
`eq:rnHolder` (`prop:rncont`), with the raised moment order of D2. -/
theorem isRnField_holder_fixed_moment_le :
    ∀ p α γ : ℝ, 56 < p → α ∈ Set.Ioo 0 (1 / 14 - 4 / p) →
      γ ∈ Set.Ioo 0 (1 / 2 - 4 / p) →
      ∀ q : ℝ, (33 / 5 : ℝ) * p ≤ q → ∃ C : ℝ, 0 < C ∧
        ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ), IsWhiteNoise P W →
        ∀ Z : Ω → C(↥timeOrderedQuadruples × ℝ, ℝ), IsNormalizedGreenField P W Z →
        ∀ β T K : ℝ, 1 ≤ T → 1 ≤ K →
          let D : ℝ≥0∞ := ⨆ (r : ℝ) (hr : r ∈ Set.Icc 0 (2 * T)),
            ∫⁻ ω, ENNReal.ofReal |Z ω (⟨(0, 0, r, 0), hr.1⟩, β)| ^ q ∂P
          (∫⁻ ω, (endpointHolderSeminorm α γ (timeSpaceBox T K)
            (fun a => Z ω (⟨a.1, a.2.1⟩, β))) ^ p ∂P) ≤
            ENNReal.ofReal (C * |β| ^ p * T ^ (2 * p) * K ^ p) * D ^ (p / q) := by
  intro p α γ hp hα hγ q hq
  have hp0 : 0 < p := by linarith
  have h4p : 0 < 4 / p := by positivity
  have hq0 : 0 < q := by linarith
  have hpq : p ≤ q := by linarith
  have hpq0 : 0 ≤ p / q := by positivity
  have h16 : 16 / q ≤ 4 / p := by
    rw [div_le_div_iff₀ hq0 hp0]; linarith
  obtain ⟨Ci, hCi, hinc⟩ := isRnField_coordinate_fixed_increment_moment_le.{u} q (by linarith)
  -- the orders `τ` of the chart increments (space, space, time, time)
  let τ : Fin 4 → ℝ := ![q / 2, q / 2, q / 14, q / 14]
  have hτ : ∀ i, ((2 + 2 : ℕ) : ℝ) < τ i := by
    intro i
    fin_cases i <;> simp [τ] <;> linarith
  obtain ⟨Ck, hk⟩ := kc_continuous_holder_moment_le.{u} 2 τ q hτ hq0
  -- the Hölder exponents in chart order
  let σ : Fin 4 → ℝ := ![γ, γ, α, α]
  have hsum : ∑ j, (τ j)⁻¹ = 32 / q := by
    simp only [τ, Fin.sum_univ_four, Matrix.cons_val]
    field_simp
    ring
  have hσ : ∀ i, σ i ∈ Set.Ioo 0 (τ i * (1 - ∑ j, (τ j)⁻¹) / q) := by
    rw [hsum]
    have e2 : q / 2 * (1 - 32 / q) / q = 1 / 2 - 16 / q := by field_simp; ring
    have e14 : q / 14 * (1 - 32 / q) / q = 1 / 14 - 16 / q / 7 := by field_simp; ring
    intro i
    fin_cases i
    · simp only [σ, τ, Fin.zero_eta, Matrix.cons_val, e2]
      exact ⟨hγ.1, by linarith [hγ.2]⟩
    · simp only [σ, τ, Fin.mk_one, Matrix.cons_val, e2]
      exact ⟨hγ.1, by linarith [hγ.2]⟩
    · simp only [σ, τ, Fin.reduceFinMk, Matrix.cons_val, e14]
      exact ⟨hα.1, by linarith [hα.2]⟩
    · simp only [σ, τ, Fin.reduceFinMk, Matrix.cons_val, e14]
      exact ⟨hα.1, by linarith [hα.2]⟩
  set Ck' : ℝ := max (Ck σ) 0
  have hCk' : 0 ≤ Ck' := le_max_right _ _
  refine ⟨(Ci * Ck') ^ (p / q) * 2 ^ p + 1, by positivity, ?_⟩
  intro Ω _ P _ W hW Z hZ β T K hT hK D
  -- the trivial case: an infinite moment factor at a nonzero temperature
  by_cases hDβ : D = ⊤ ∧ β ≠ 0
  · obtain ⟨hD, hβ⟩ := hDβ
    have hpos : 0 < (((Ci * Ck') ^ (p / q) * 2 ^ p + 1) * |β| ^ p * T ^ (2 * p) * K ^ p) := by
      have : 0 < |β| := abs_pos.mpr hβ
      positivity
    rw [hD, ENNReal.top_rpow_of_pos (by positivity), ENNReal.mul_top
      (ENNReal.ofReal_pos.mpr hpos).ne']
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
  set L : ℝ := 2 ^ q * T ^ (2 * q) * K ^ q with hL
  set A : ℝ := Ci * |β| ^ q * L * D.toReal with hA
  have hA0 : 0 ≤ A := by positivity
  -- the increment bound in chart coordinates
  have hincF : ∀ r s : ↥(kolmogorovChentsovIndexSet 2 0),
      ∫⁻ ω, ENNReal.ofReal |F ω s - F ω r| ^ q ∂P ≤
        ENNReal.ofReal (A * ∑ i, |s.1 i - r.1 i| ^ τ i) := by
    intro r s
    obtain ⟨hos, hss, hts, hys, hxs⟩ := (e s).2
    obtain ⟨hor, hsr, htr, hyr, hxr⟩ := (e r).2
    have key : ∫⁻ ω, ENNReal.ofReal |F ω s - F ω r| ^ q ∂P ≤
        ENNReal.ofReal (Ci * |β| ^ q * (T ^ (7 * q / 4) * K ^ q *
          (|(e s).1.1 - (e r).1.1| ^ (q / 14) + |(e s).1.2.2.1 - (e r).1.2.2.1| ^ (q / 14)) +
          |(e s).1.2.1 - (e r).1.2.1| ^ (q / 2) + |(e s).1.2.2.2 - (e r).1.2.2.2| ^ (q / 2))) *
            D :=
      hinc Ω P W hW Z hZ T K β (e s).1.1 (e s).1.2.1 (e s).1.2.2.1 (e s).1.2.2.2 (e r).1.1
        (e r).1.2.1 (e r).1.2.2.1 (e r).1.2.2.2 hos hor hT hK (abs_le.mpr hss) (abs_le.mpr hts)
        (abs_le.mpr hsr) (abs_le.mpr htr) (abs_le.mpr hys) (abs_le.mpr hxs) (abs_le.mpr hyr)
        (abs_le.mpr hxr)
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
    have hreal : Ci * |β| ^ q * (T ^ (7 * q / 4) * K ^ q * ((2 * T) ^ (q / 14) *
          |s.1 2 - r.1 2| ^ (q / 14) + (2 * T) ^ (q / 14) * |s.1 3 - r.1 3| ^ (q / 14)) +
          (2 * K) ^ (q / 2) * |s.1 0 - r.1 0| ^ (q / 2) +
          (2 * K) ^ (q / 2) * |s.1 1 - r.1 1| ^ (q / 2)) ≤
        Ci * |β| ^ q * L * ∑ i, |s.1 i - r.1 i| ^ τ i := by
      rw [Fin.sum_univ_four]
      simp only [τ, Matrix.cons_val]
      have hT2 : 1 ≤ 2 * T := by linarith
      have hK2 : 1 ≤ 2 * K := by linarith
      have hT0 : 0 ≤ T := by linarith
      have hK0 : 0 ≤ K := by linarith
      have l1 : T ^ (7 * q / 4) * K ^ q * (2 * T) ^ (q / 14) ≤ L := by
        rw [Real.mul_rpow (by norm_num) hT0, hL]
        have a1 : (2 : ℝ) ^ (q / 14) ≤ 2 ^ q :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        have a2 : T ^ (7 * q / 4) * T ^ (q / 14) ≤ T ^ (2 * q) := by
          rw [← Real.rpow_add (by linarith)]
          exact Real.rpow_le_rpow_of_exponent_le hT (by linarith)
        calc T ^ (7 * q / 4) * K ^ q * (2 ^ (q / 14) * T ^ (q / 14))
            = 2 ^ (q / 14) * (T ^ (7 * q / 4) * T ^ (q / 14)) * K ^ q := by ring
          _ ≤ 2 ^ q * T ^ (2 * q) * K ^ q :=
            mul_le_mul_of_nonneg_right (mul_le_mul a1 a2 (by positivity) (by positivity))
              (by positivity)
      have l2 : (2 * K) ^ (q / 2) ≤ L := by
        rw [Real.mul_rpow (by norm_num) hK0, hL]
        have a1 : (2 : ℝ) ^ (q / 2) ≤ 2 ^ q :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        have a2 : K ^ (q / 2) ≤ K ^ q := Real.rpow_le_rpow_of_exponent_le hK (by linarith)
        have a3 : 1 ≤ T ^ (2 * q) := Real.one_le_rpow hT (by positivity)
        calc 2 ^ (q / 2) * K ^ (q / 2) ≤ 2 ^ q * 1 * K ^ q :=
              by rw [mul_one]; exact mul_le_mul a1 a2 (by positivity) (by positivity)
          _ ≤ 2 ^ q * T ^ (2 * q) * K ^ q := by gcongr
      have n0 : 0 ≤ |s.1 0 - r.1 0| ^ (q / 2) := by positivity
      have n1 : 0 ≤ |s.1 1 - r.1 1| ^ (q / 2) := by positivity
      have n2 : 0 ≤ |s.1 2 - r.1 2| ^ (q / 14) := by positivity
      have n3 : 0 ≤ |s.1 3 - r.1 3| ^ (q / 14) := by positivity
      have m2 := mul_le_mul_of_nonneg_right l1 n2
      have m3 := mul_le_mul_of_nonneg_right l1 n3
      have m0 := mul_le_mul_of_nonneg_right l2 n0
      have m1 := mul_le_mul_of_nonneg_right l2 n1
      have hin : T ^ (7 * q / 4) * K ^ q * ((2 * T) ^ (q / 14) * |s.1 2 - r.1 2| ^ (q / 14) +
            (2 * T) ^ (q / 14) * |s.1 3 - r.1 3| ^ (q / 14)) +
          (2 * K) ^ (q / 2) * |s.1 0 - r.1 0| ^ (q / 2) +
          (2 * K) ^ (q / 2) * |s.1 1 - r.1 1| ^ (q / 2) ≤
          L * (|s.1 0 - r.1 0| ^ (q / 2) + |s.1 1 - r.1 1| ^ (q / 2) +
            |s.1 2 - r.1 2| ^ (q / 14) + |s.1 3 - r.1 3| ^ (q / 14)) := by
        linarith
      calc Ci * |β| ^ q * (T ^ (7 * q / 4) * K ^ q * ((2 * T) ^ (q / 14) *
            |s.1 2 - r.1 2| ^ (q / 14) + (2 * T) ^ (q / 14) * |s.1 3 - r.1 3| ^ (q / 14)) +
            (2 * K) ^ (q / 2) * |s.1 0 - r.1 0| ^ (q / 2) +
            (2 * K) ^ (q / 2) * |s.1 1 - r.1 1| ^ (q / 2))
          ≤ Ci * |β| ^ q * (L * (|s.1 0 - r.1 0| ^ (q / 2) + |s.1 1 - r.1 1| ^ (q / 2) +
            |s.1 2 - r.1 2| ^ (q / 14) + |s.1 3 - r.1 3| ^ (q / 14))) :=
            mul_le_mul_of_nonneg_left hin (by positivity)
        _ = _ := by ring
    have hX0 : 0 ≤ Ci * |β| ^ q * L * ∑ i, |s.1 i - r.1 i| ^ τ i := by positivity
    have hor0 : D ≠ ⊤ ∨ Ci * |β| ^ q * L * ∑ i, |s.1 i - r.1 i| ^ τ i = 0 := by
      rcases hDβ' with hD | hβ
      · exact Or.inl hD
      · right
        rw [hβ, abs_zero, Real.zero_rpow hq0.ne']
        ring
    refine key.trans ((mul_le_mul' (ENNReal.ofReal_le_ofReal hreal) le_rfl).trans
      ((ofReal_mul_le_toReal hX0 hor0).trans (le_of_eq ?_)))
    congr 1
    rw [hA]
    ring
  -- Kolmogorov–Chentsov at the raised order
  have hKC := hk 0 ⟨le_rfl, one_pos⟩ Ω P F (ae_of_all _ hFc) hFm A hA0 hincF σ hσ
  -- the seminorm on the box is at most the chart seminorm
  have hcmp : ∀ ω, endpointHolderSeminorm α γ (timeSpaceBox T K) (f ω) ≤
      ⨆ (r : ↥(kolmogorovChentsovIndexSet 2 0)) (s : ↥(kolmogorovChentsovIndexSet 2 0)) (_ : r ≠ s),
        ENNReal.ofReal (|F ω s - F ω r| / ∑ i, |s.1 i - r.1 i| ^ σ i) := fun ω =>
    holderSYTX_le_chart (by linarith) (by linarith) hα.1 hγ.1 e he (f ω)
  -- Jensen from `q` to `p`
  calc (∫⁻ ω, (endpointHolderSeminorm α γ (timeSpaceBox T K) (f ω)) ^ p ∂P)
      ≤ (∫⁻ ω, (endpointHolderSeminorm α γ (timeSpaceBox T K) (f ω)) ^ q ∂P) ^ (p / q) :=
        lintegral_rpow_le_rpow_lintegral_rpow Ω P _ p q hp0 hpq
    _ ≤ (∫⁻ ω, (⨆ (r : ↥(kolmogorovChentsovIndexSet 2 0)) (s : ↥(kolmogorovChentsovIndexSet 2 0)) (_ : r ≠ s),
          ENNReal.ofReal (|F ω s - F ω r| / ∑ i, |s.1 i - r.1 i| ^ σ i)) ^ q ∂P) ^ (p / q) := by
        gcongr with ω
        exact hcmp ω
    _ ≤ (ENNReal.ofReal (A * Ck')) ^ (p / q) := by
        gcongr
        refine hKC.trans (ENNReal.ofReal_le_ofReal ?_)
        exact mul_le_mul_of_nonneg_left (le_max_left _ _) hA0
    _ = ENNReal.ofReal ((Ci * |β| ^ q * L * Ck' * D.toReal) ^ (p / q)) := by
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hpq0, hA]
        congr 2
        ring
    _ ≤ ENNReal.ofReal ((Ci * |β| ^ q * L * Ck') ^ (p / q)) * D ^ (p / q) :=
        ofReal_rpow_toReal_le (by positivity) hpq0
    _ ≤ _ := by
        gcongr
        -- `(Ci |β|^q 2^q T^{2q} K^q Ck')^{p/q} = (Ci Ck')^{p/q} 2^p |β|^p T^{2p} K^p`
        have hq' : q * (p / q) = p := by field_simp
        have hpow : ∀ x : ℝ, 0 ≤ x → (x ^ q) ^ (p / q) = x ^ p := fun x hx => by
          rw [← Real.rpow_mul hx, hq']
        have hT0 : 0 ≤ T := by linarith
        have hK0 : 0 ≤ K := by linarith
        have hTT : (T ^ (2 * q)) ^ (p / q) = T ^ (2 * p) := by
          rw [← Real.rpow_mul hT0]; congr 1; field_simp
        rw [hL, show Ci * |β| ^ q * (2 ^ q * T ^ (2 * q) * K ^ q) * Ck' =
            (Ci * Ck') * (2 ^ q * (|β| ^ q * (T ^ (2 * q) * K ^ q))) by ring,
          Real.mul_rpow (x := Ci * Ck') (y := 2 ^ q * (|β| ^ q * (T ^ (2 * q) * K ^ q)))
            (by positivity) (by positivity),
          Real.mul_rpow (x := (2 : ℝ) ^ q) (y := |β| ^ q * (T ^ (2 * q) * K ^ q))
            (by positivity) (by positivity),
          Real.mul_rpow (x := |β| ^ q) (y := T ^ (2 * q) * K ^ q) (by positivity)
            (by positivity),
          Real.mul_rpow (x := T ^ (2 * q)) (y := K ^ q) (by positivity) (by positivity),
          hpow 2 (by norm_num), hpow |β| (abs_nonneg _), hpow K hK0, hTT]
        have h1 : 0 ≤ |β| ^ p * T ^ (2 * p) * K ^ p := by positivity
        nlinarith [mul_nonneg h1 (by positivity : (0 : ℝ) ≤ (Ci * Ck') ^ (p / q) * 2 ^ p)]

end GreensCDRP
end
