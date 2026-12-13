module

public import GreensCDRP.Continuity.RnFieldMomentFamily
public import GreensCDRP.Continuity.RnFieldChartComparison
import GreensCDRP.Continuity.RnFieldIsotropicMomentAlgebra
import GreensCDRP.Chaos.Positivity.InverseHolder
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.Tactic
/-! # Reciprocal increments in the CDRP charts

The reciprocal argument of `prop:rncont` uses the same chart increment bound
at raised order and at the printed order. The fixed-temperature version
keeps its positive envelope. -/

@[expose] public section
namespace GreensCDRP.Continuity
open MeasureTheory
open scoped ENNReal

/-- The joint reciprocal increment is controlled by three-factor Hölder, positive
increments, and the negative envelope at `B′ ≥ B` (`prop:nogapbd`(ii), `prop:rncont`). -/
lemma inv_chart_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ}
    (hW : IsWhiteNoise P W) {Z : Ω → C(↥timeOrderedQuadruples × ℝ, ℝ)} (hZ : IsNormalizedGreenField P W Z)
    {I : (k : ℕ) → (Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)) →L[ℝ] Lp ℝ 2 P)}
    (hI : ∀ k, IsMultipleWienerIntegral P W k (I k)) {V : ℝ → ℝ → ℝ → ℝ → ℝ → Lp ℝ 2 P}
    (hV : ∀ β s y t x : ℝ, s ≤ t → HasChaosSeriesSum P I β
      (fun k q => rhoK k s y t x q / heat (t - s) (x - y)) (V β s y t x))
    (hrep : ∀ (s y t x β : ℝ) (h : s ≤ t),
      (fun ω => Z ω (⟨(s, y, t, x), h⟩, β)) =ᵐ[P] fun ω => 1 + V β s y t x ω)
    (hpos : ∀ᵐ ω ∂P, ∀ (s y t x β : ℝ) (h : s ≤ t), 0 < Z ω (⟨(s, y, t, x), h⟩, β))
    {q θ₁ θ₂ Ci T K B B' : ℝ} (hq0 : 0 < q) (hθ₁ : θ₁ ∈ Set.Ioo 0 1) (hθ₂ : θ₂ ∈ Set.Ioo 0 1)
    (hθ : θ₁ + 2 * θ₂ = 1) (hCi : 0 < Ci) (hT : 1 ≤ T) (hK : 1 ≤ K) (hB : 1 ≤ B)
    (hinc : ∀ (s₁ y₁ t₁ x₁ β₁ s₂ y₂ t₂ x₂ β₂ : ℝ) (h₁ : s₁ ≤ t₁) (h₂ : s₂ ≤ t₂),
      |s₁| ≤ T → |t₁| ≤ T → |s₂| ≤ T → |t₂| ≤ T →
      |y₁| ≤ K → |x₁| ≤ K → |y₂| ≤ K → |x₂| ≤ K → |β₁| ≤ B → |β₂| ≤ B →
      (∫⁻ ω, ENNReal.ofReal
        |Z ω (⟨(s₁, y₁, t₁, x₁), h₁⟩, β₁) - Z ω (⟨(s₂, y₂, t₂, x₂), h₂⟩, β₂)| ^ (q / θ₁) ∂P) ≤
        ENNReal.ofReal (Ci * Real.exp (Ci * B ^ 4 * T) *
          (K ^ (q / θ₁) * (|s₁ - s₂| ^ (q / θ₁ / 14) + |t₁ - t₂| ^ (q / θ₁ / 14)) +
            |y₁ - y₂| ^ (q / θ₁ / 2) + |x₁ - x₂| ^ (q / θ₁ / 2) + |β₁ - β₂| ^ (q / θ₁))))
    {Dm : ℝ≥0∞} (hDm : Dm = ⨆ (r : ℝ) (hr : r ∈ Set.Icc 0 (2 * T)),
      ∫⁻ ω, momentWeight (-q / θ₂) (Z ω (⟨(0, 0, r, 0), hr.1⟩, B')) ∂P)
    (hDm_fin : Dm < ∞) (hDm1 : 1 ≤ Dm) (hBB : B ≤ B')
    (e : ↥(kolmogorovChentsovIndexSet 3 0) ≃ₜ ↥(timeSpaceBox T K ×ˢ Set.Icc (-B) B))
    (he : ∀ r, (e r).1.1 = (-T + 2 * T * r.1 3, -K + 2 * K * r.1 0,
            -T + 2 * T * r.1 4, -K + 2 * K * r.1 1) ∧ (e r).1.2 = -B + 2 * B * r.1 2)
    (r s : ↥(kolmogorovChentsovIndexSet 3 0)) :
    ∫⁻ ω, ENNReal.ofReal |(Z ω (⟨(e s).1.1, (e s).2.1.1⟩, (e s).1.2))⁻¹ -
        (Z ω (⟨(e r).1.1, (e r).2.1.1⟩, (e r).1.2))⁻¹| ^ q ∂P ≤
      ENNReal.ofReal ((Ci ^ θ₁ + Ci) * Real.exp ((Ci ^ θ₁ + Ci) * B ^ 4 * T) *
        ((2 * T) ^ q * (2 * K) ^ q * (2 * B) ^ q) * Dm.toReal ^ (2 * θ₂) *
          (|s.1 0 - r.1 0| ^ (q / 2) + |s.1 1 - r.1 1| ^ (q / 2) + |s.1 2 - r.1 2| ^ q +
            |s.1 3 - r.1 3| ^ (q / 14) + |s.1 4 - r.1 4| ^ (q / 14))) := by
  have hθ₁0 : 0 < θ₁ := hθ₁.1
  have hθ₂0 : 0 < θ₂ := hθ₂.1
  have hb0 : -q / θ₂ < 0 := div_neg_of_neg_of_pos (by linarith) hθ₂0
  have hqq : q ≤ q / θ₁ := by rw [le_div_iff₀ hθ₁0]; nlinarith [hθ₁.2]
  have hq₁θ : q / θ₁ * θ₁ = q := by field_simp
  obtain ⟨⟨hos, hss, hts, hys, hxs⟩, hbs⟩ := (e s).2
  obtain ⟨⟨hor, hsr, htr, hyr, hxr⟩, hbr⟩ := (e r).2
  set X : Ω → ℝ := fun ω => Z ω (⟨(e s).1.1, hos⟩, (e s).1.2) with hX
  set Y : Ω → ℝ := fun ω => Z ω (⟨(e r).1.1, hor⟩, (e r).1.2) with hY
  have hXm : Measurable X := (ContinuousMap.measurable_eval _).comp hZ.1
  have hYm : Measurable Y := (ContinuousMap.measurable_eval _).comp hZ.1
  have hXY : ∀ᵐ ω ∂P, 0 < X ω ∧ 0 < Y ω := by
    filter_upwards [hpos] with ω hω
    exact ⟨hω _ _ _ _ _ _, hω _ _ _ _ _ _⟩
  -- the positive increments at order `q/θ₁`, in chart coordinates
  have key := hinc (e s).1.1.1 (e s).1.1.2.1 (e s).1.1.2.2.1 (e s).1.1.2.2.2 (e s).1.2
    (e r).1.1.1 (e r).1.1.2.1 (e r).1.1.2.2.1 (e r).1.1.2.2.2 (e r).1.2 hos hor
    (abs_le.mpr hss) (abs_le.mpr hts) (abs_le.mpr hsr) (abs_le.mpr htr) (abs_le.mpr hys)
    (abs_le.mpr hxs) (abs_le.mpr hyr) (abs_le.mpr hxr) (abs_le.mpr hbs) (abs_le.mpr hbr)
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
    chart_abs_scale_rpow (by positivity)] at key
  set R : ℝ := Ci * Real.exp (Ci * B ^ 4 * T) * (K ^ (q / θ₁) *
    ((2 * T) ^ (q / θ₁ / 14) * |s.1 3 - r.1 3| ^ (q / θ₁ / 14) +
      (2 * T) ^ (q / θ₁ / 14) * |s.1 4 - r.1 4| ^ (q / θ₁ / 14)) +
    (2 * K) ^ (q / θ₁ / 2) * |s.1 0 - r.1 0| ^ (q / θ₁ / 2) +
    (2 * K) ^ (q / θ₁ / 2) * |s.1 1 - r.1 1| ^ (q / θ₁ / 2) +
    (2 * B) ^ (q / θ₁) * |s.1 2 - r.1 2| ^ (q / θ₁)) with hR
  have hR0 : 0 ≤ R := by rw [hR]; positivity
  have hRθ := inv_real (a0 := s.1 0 - r.1 0) (a1 := s.1 1 - r.1 1) (a2 := s.1 2 - r.1 2)
    (a3 := s.1 3 - r.1 3) (a4 := s.1 4 - r.1 4) (Cm := Ci ^ θ₁ + Ci) hq0 hqq hq₁θ hθ₁0 hθ₁.2
    hCi rfl hT hK hB
  rw [← hR] at hRθ
  -- the negative moments at the two end points
  have hdur : ∀ u : ↥(timeSpaceBox T K ×ˢ Set.Icc (-B) B), u.1.1.2.2.1 - u.1.1.1 ≤ 2 * T :=
    fun u => by
      obtain ⟨⟨-, h1, h2, -, -⟩, -⟩ := u.2
      linarith [h1.1, h2.2]
  have hβu : ∀ u : ↥(timeSpaceBox T K ×ˢ Set.Icc (-B) B), |u.1.2| ≤ B' :=
    fun u => (abs_le.mpr u.2.2).trans hBB
  have hU : ∫⁻ ω, ENNReal.ofReal (X ω) ^ (-q / θ₂) ∂P ≤ Dm := by
    rw [hDm]
    exact rnField_negative_point_moment_le hW hI hV hrep hb0 (by linarith) _ _ _ _ _ hos (hdur (e s)) (hβu (e s))
  have hVv : ∫⁻ ω, ENNReal.ofReal (Y ω) ^ (-q / θ₂) ∂P ≤ Dm := by
    rw [hDm]
    exact rnField_negative_point_moment_le hW hI hV hrep hb0 (by linarith) _ _ _ _ _ hor (hdur (e r)) (hβu (e r))
  have hH := inverse_increment_moment_le Ω P X Y q θ₁ θ₂ hXm hYm hq0 hθ₁ hθ₂ hθ hXY
  dsimp only at hH
  obtain ⟨hbd, -, -, -⟩ := hH (lt_of_le_of_lt key ENNReal.ofReal_lt_top)
    (lt_of_le_of_lt hU hDm_fin) (lt_of_le_of_lt hVv hDm_fin)
  have hDm0 : Dm ≠ 0 := (lt_of_lt_of_le one_pos hDm1).ne'
  have hDm2 : Dm ^ θ₂ * Dm ^ θ₂ = ENNReal.ofReal (Dm.toReal ^ (2 * θ₂)) := by
    rw [← ENNReal.rpow_add _ _ hDm0 hDm_fin.ne,
      ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by positivity),
      ENNReal.ofReal_toReal hDm_fin.ne]
    congr 1
    ring
  have hDn0 : 0 ≤ Dm.toReal ^ (2 * θ₂) := Real.rpow_nonneg ENNReal.toReal_nonneg _
  calc ∫⁻ ω, ENNReal.ofReal |(Z ω (⟨(e s).1.1, (e s).2.1.1⟩, (e s).1.2))⁻¹ -
        (Z ω (⟨(e r).1.1, (e r).2.1.1⟩, (e r).1.2))⁻¹| ^ q ∂P
      = ∫⁻ ω, ENNReal.ofReal |(X ω)⁻¹ - (Y ω)⁻¹| ^ q ∂P := rfl
    _ ≤ (∫⁻ ω, ENNReal.ofReal |X ω - Y ω| ^ (q / θ₁) ∂P) ^ θ₁ *
          (∫⁻ ω, ENNReal.ofReal (X ω) ^ (-q / θ₂) ∂P) ^ θ₂ *
            (∫⁻ ω, ENNReal.ofReal (Y ω) ^ (-q / θ₂) ∂P) ^ θ₂ := hbd
    _ ≤ ENNReal.ofReal R ^ θ₁ * Dm ^ θ₂ * Dm ^ θ₂ :=
        mul_le_mul' (mul_le_mul' (ENNReal.rpow_le_rpow key hθ₁0.le)
          (ENNReal.rpow_le_rpow hU hθ₂0.le)) (ENNReal.rpow_le_rpow hVv hθ₂0.le)
    _ = ENNReal.ofReal (R ^ θ₁ * Dm.toReal ^ (2 * θ₂)) := by
        rw [ENNReal.ofReal_rpow_of_nonneg hR0 hθ₁0.le, mul_assoc, hDm2,
          ← ENNReal.ofReal_mul (Real.rpow_nonneg hR0 _)]
    _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        calc R ^ θ₁ * Dm.toReal ^ (2 * θ₂)
            ≤ ((Ci ^ θ₁ + Ci) * Real.exp ((Ci ^ θ₁ + Ci) * B ^ 4 * T) *
                ((2 * T) ^ q * (2 * K) ^ q * (2 * B) ^ q) *
                (|s.1 0 - r.1 0| ^ (q / 2) + |s.1 1 - r.1 1| ^ (q / 2) + |s.1 2 - r.1 2| ^ q +
                  |s.1 3 - r.1 3| ^ (q / 14) + |s.1 4 - r.1 4| ^ (q / 14))) *
              Dm.toReal ^ (2 * θ₂) := mul_le_mul_of_nonneg_right hRθ hDn0
          _ = _ := by ring

/-- At fixed temperature, three-factor Hölder retains the positive envelope and
bounds the two negative moments at horizon `2T` (`prop:nogapbd`(ii), `prop:rncont`). -/
lemma inv_chart_bound_fixed {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ}
    (hW : IsWhiteNoise P W) {Z : Ω → C(↥timeOrderedQuadruples × ℝ, ℝ)} (hZ : IsNormalizedGreenField P W Z)
    {I : (k : ℕ) → (Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)) →L[ℝ] Lp ℝ 2 P)}
    (hI : ∀ k, IsMultipleWienerIntegral P W k (I k)) {V : ℝ → ℝ → ℝ → ℝ → ℝ → Lp ℝ 2 P}
    (hV : ∀ β s y t x : ℝ, s ≤ t → HasChaosSeriesSum P I β
      (fun k q => rhoK k s y t x q / heat (t - s) (x - y)) (V β s y t x))
    (hrep : ∀ (s y t x β : ℝ) (h : s ≤ t),
      (fun ω => Z ω (⟨(s, y, t, x), h⟩, β)) =ᵐ[P] fun ω => 1 + V β s y t x ω)
    (hpos : ∀ᵐ ω ∂P, ∀ (s y t x β : ℝ) (h : s ≤ t), 0 < Z ω (⟨(s, y, t, x), h⟩, β))
    {q θ₁ θ₂ Ci T K β : ℝ} (hq0 : 0 < q) (hθ₁ : θ₁ ∈ Set.Ioo 0 1) (hθ₂ : θ₂ ∈ Set.Ioo 0 1)
    (hθ : θ₁ + 2 * θ₂ = 1) (hCi : 0 ≤ Ci) (hT : 1 ≤ T) (hK : 1 ≤ K)
    {Dp : ℝ≥0∞} (hDp_fin : Dp < ∞)
    (hinc : ∀ (s₁ y₁ t₁ x₁ s₂ y₂ t₂ x₂ : ℝ) (h₁ : s₁ ≤ t₁) (h₂ : s₂ ≤ t₂),
      |s₁| ≤ T → |t₁| ≤ T → |s₂| ≤ T → |t₂| ≤ T →
      |y₁| ≤ K → |x₁| ≤ K → |y₂| ≤ K → |x₂| ≤ K →
      (∫⁻ ω, ENNReal.ofReal
        |Z ω (⟨(s₁, y₁, t₁, x₁), h₁⟩, β) - Z ω (⟨(s₂, y₂, t₂, x₂), h₂⟩, β)| ^ (q / θ₁) ∂P) ≤
        ENNReal.ofReal (Ci * |β| ^ (q / θ₁) *
          (T ^ (7 * (q / θ₁) / 4) * K ^ (q / θ₁) *
            (|s₁ - s₂| ^ (q / θ₁ / 14) + |t₁ - t₂| ^ (q / θ₁ / 14)) +
            |y₁ - y₂| ^ (q / θ₁ / 2) + |x₁ - x₂| ^ (q / θ₁ / 2))) * Dp)
    {Dm : ℝ≥0∞} (hDm : Dm = ⨆ (r : ℝ) (hr : r ∈ Set.Icc 0 (2 * T)),
      ∫⁻ ω, momentWeight (-q / θ₂) (Z ω (⟨(0, 0, r, 0), hr.1⟩, β)) ∂P)
    (hDm_fin : Dm < ∞) (hDm1 : 1 ≤ Dm)
    (e : ↥(kolmogorovChentsovIndexSet 2 0) ≃ₜ ↥(timeSpaceBox T K))
    (he : ∀ r, (e r).1 = (-T + 2 * T * r.1 2, -K + 2 * K * r.1 0,
            -T + 2 * T * r.1 3, -K + 2 * K * r.1 1))
    (r s : ↥(kolmogorovChentsovIndexSet 2 0)) :
    ∫⁻ ω, ENNReal.ofReal |(Z ω (⟨(e s).1, (e s).2.1⟩, β))⁻¹ -
        (Z ω (⟨(e r).1, (e r).2.1⟩, β))⁻¹| ^ q ∂P ≤
      ENNReal.ofReal (Ci ^ θ₁ * |β| ^ q * (2 ^ q * T ^ (2 * q) * K ^ q) *
        Dp.toReal ^ θ₁ * Dm.toReal ^ (2 * θ₂) *
          (|s.1 0 - r.1 0| ^ (q / 2) + |s.1 1 - r.1 1| ^ (q / 2) +
            |s.1 2 - r.1 2| ^ (q / 14) + |s.1 3 - r.1 3| ^ (q / 14))) := by
  have hθ₁0 : 0 < θ₁ := hθ₁.1
  have hθ₂0 : 0 < θ₂ := hθ₂.1
  have hb0 : -q / θ₂ < 0 := div_neg_of_neg_of_pos (by linarith) hθ₂0
  have hqq : q ≤ q / θ₁ := by rw [le_div_iff₀ hθ₁0]; nlinarith [hθ₁.2]
  have hq₁θ : q / θ₁ * θ₁ = q := by field_simp
  obtain ⟨hos, hss, hts, hys, hxs⟩ := (e s).2
  obtain ⟨hor, hsr, htr, hyr, hxr⟩ := (e r).2
  set X : Ω → ℝ := fun ω => Z ω (⟨(e s).1, hos⟩, β) with hX
  set Y : Ω → ℝ := fun ω => Z ω (⟨(e r).1, hor⟩, β) with hY
  have hXm : Measurable X := (ContinuousMap.measurable_eval _).comp hZ.1
  have hYm : Measurable Y := (ContinuousMap.measurable_eval _).comp hZ.1
  have hXY : ∀ᵐ ω ∂P, 0 < X ω ∧ 0 < Y ω := by
    filter_upwards [hpos] with ω hω
    exact ⟨hω _ _ _ _ _ _, hω _ _ _ _ _ _⟩
  -- the positive increments at order `q/θ₁`, in chart coordinates
  have key := hinc (e s).1.1 (e s).1.2.1 (e s).1.2.2.1 (e s).1.2.2.2 (e r).1.1
    (e r).1.2.1 (e r).1.2.2.1 (e r).1.2.2.2 hos hor (abs_le.mpr hss) (abs_le.mpr hts)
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
  set R : ℝ := Ci * |β| ^ (q / θ₁) * (T ^ (7 * (q / θ₁) / 4) * K ^ (q / θ₁) *
    ((2 * T) ^ (q / θ₁ / 14) * |s.1 2 - r.1 2| ^ (q / θ₁ / 14) +
      (2 * T) ^ (q / θ₁ / 14) * |s.1 3 - r.1 3| ^ (q / θ₁ / 14)) +
    (2 * K) ^ (q / θ₁ / 2) * |s.1 0 - r.1 0| ^ (q / θ₁ / 2) +
    (2 * K) ^ (q / θ₁ / 2) * |s.1 1 - r.1 1| ^ (q / θ₁ / 2)) with hR
  have hR0 : 0 ≤ R := by rw [hR]; positivity
  have hRθ := inv_real_fixed (a0 := s.1 0 - r.1 0) (a1 := s.1 1 - r.1 1)
    (a2 := s.1 2 - r.1 2) (a3 := s.1 3 - r.1 3) (Ci := Ci) (b := |β|) hq0 hqq hq₁θ hθ₁0 hθ₁.2
    hCi (abs_nonneg β) hT hK
  rw [← hR] at hRθ
  -- the negative moments at the two end points
  have hdur : ∀ u : ↥(timeSpaceBox T K), u.1.2.2.1 - u.1.1 ≤ 2 * T := fun u => by
    obtain ⟨-, h1, h2, -, -⟩ := u.2
    linarith [h1.1, h2.2]
  have hU : ∫⁻ ω, ENNReal.ofReal (X ω) ^ (-q / θ₂) ∂P ≤ Dm := by
    rw [hDm]
    exact rnField_negative_point_moment_le_fixed hW hI hV hrep hb0 (by linarith) _ _ _ _ _ hos (hdur (e s))
  have hVv : ∫⁻ ω, ENNReal.ofReal (Y ω) ^ (-q / θ₂) ∂P ≤ Dm := by
    rw [hDm]
    exact rnField_negative_point_moment_le_fixed hW hI hV hrep hb0 (by linarith) _ _ _ _ _ hor (hdur (e r))
  have hH := inverse_increment_moment_le Ω P X Y q θ₁ θ₂ hXm hYm hq0 hθ₁ hθ₂ hθ hXY
  dsimp only at hH
  obtain ⟨hbd, -, -, -⟩ := hH
    (lt_of_le_of_lt key (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hDp_fin))
    (lt_of_le_of_lt hU hDm_fin) (lt_of_le_of_lt hVv hDm_fin)
  have hDm0 : Dm ≠ 0 := (lt_of_lt_of_le one_pos hDm1).ne'
  have hDm2 : Dm ^ θ₂ * Dm ^ θ₂ = ENNReal.ofReal (Dm.toReal ^ (2 * θ₂)) := by
    rw [← ENNReal.rpow_add _ _ hDm0 hDm_fin.ne,
      ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by positivity),
      ENNReal.ofReal_toReal hDm_fin.ne]
    congr 1
    ring
  have hDpθ : Dp ^ θ₁ = ENNReal.ofReal (Dp.toReal ^ θ₁) := by
    rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hθ₁0.le,
      ENNReal.ofReal_toReal hDp_fin.ne]
  have hDp0 : 0 ≤ Dp.toReal ^ θ₁ := Real.rpow_nonneg ENNReal.toReal_nonneg _
  have hDn0 : 0 ≤ Dm.toReal ^ (2 * θ₂) := Real.rpow_nonneg ENNReal.toReal_nonneg _
  have hRθ0 : 0 ≤ R ^ θ₁ := Real.rpow_nonneg hR0 _
  calc ∫⁻ ω, ENNReal.ofReal |(Z ω (⟨(e s).1, (e s).2.1⟩, β))⁻¹ -
        (Z ω (⟨(e r).1, (e r).2.1⟩, β))⁻¹| ^ q ∂P
      = ∫⁻ ω, ENNReal.ofReal |(X ω)⁻¹ - (Y ω)⁻¹| ^ q ∂P := rfl
    _ ≤ (∫⁻ ω, ENNReal.ofReal |X ω - Y ω| ^ (q / θ₁) ∂P) ^ θ₁ *
          (∫⁻ ω, ENNReal.ofReal (X ω) ^ (-q / θ₂) ∂P) ^ θ₂ *
            (∫⁻ ω, ENNReal.ofReal (Y ω) ^ (-q / θ₂) ∂P) ^ θ₂ := hbd
    _ ≤ (ENNReal.ofReal R * Dp) ^ θ₁ * Dm ^ θ₂ * Dm ^ θ₂ :=
        mul_le_mul' (mul_le_mul' (ENNReal.rpow_le_rpow key hθ₁0.le)
          (ENNReal.rpow_le_rpow hU hθ₂0.le)) (ENNReal.rpow_le_rpow hVv hθ₂0.le)
    _ = ENNReal.ofReal (R ^ θ₁) * ENNReal.ofReal (Dp.toReal ^ θ₁) * (Dm ^ θ₂ * Dm ^ θ₂) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hθ₁0.le, ENNReal.ofReal_rpow_of_nonneg hR0 hθ₁0.le,
          hDpθ, mul_assoc (ENNReal.ofReal (R ^ θ₁) * ENNReal.ofReal (Dp.toReal ^ θ₁))]
    _ = ENNReal.ofReal (R ^ θ₁ * Dp.toReal ^ θ₁ * Dm.toReal ^ (2 * θ₂)) := by
        rw [hDm2, ← ENNReal.ofReal_mul hRθ0, ← ENNReal.ofReal_mul (mul_nonneg hRθ0 hDp0)]
    _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        calc R ^ θ₁ * Dp.toReal ^ θ₁ * Dm.toReal ^ (2 * θ₂)
            ≤ (Ci ^ θ₁ * |β| ^ q * (2 ^ q * T ^ (2 * q) * K ^ q) *
                (|s.1 0 - r.1 0| ^ (q / 2) + |s.1 1 - r.1 1| ^ (q / 2) +
                  |s.1 2 - r.1 2| ^ (q / 14) + |s.1 3 - r.1 3| ^ (q / 14))) *
              Dp.toReal ^ θ₁ * Dm.toReal ^ (2 * θ₂) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hRθ hDp0) hDn0
          _ = _ := by ring

end GreensCDRP.Continuity
end
