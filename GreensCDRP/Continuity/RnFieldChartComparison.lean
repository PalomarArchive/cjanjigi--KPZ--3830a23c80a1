module

public import GreensCDRP.Continuity.RnFieldScaledCharts
public import GreensCDRP.Frozen.Assumptions.EndpointInverseTemperatureHolderSeminorm
public import GreensCDRP.Frozen.Assumptions.EndpointHolderSeminorm
import Mathlib.Tactic

/-! # Hölder seminorms under the CDRP charts

These are the five- and four-coordinate comparisons following `eq:fcases`
in the proof of `prop:rncont`. They also apply to gap boxes and reciprocals.
-/

@[expose] public section
namespace GreensCDRP
open scoped ENNReal

/-- The five-coordinate chart controls the box Hölder seminorm, in the order
`[γ, γ, η, α, α]` of `eq:fcases` (`prop:rncont`). -/
lemma holderSYTXB_le_chart {T K B α γ η δ : ℝ} (hT : 1 ≤ 2 * T) (hK : 1 ≤ 2 * K)
    (hB : 1 ≤ 2 * B) (hα : 0 < α) (hγ : 0 < γ) (hη : 0 < η)
    {Γ : Set ((ℝ × ℝ × ℝ × ℝ) × ℝ)} (e : ↥(kolmogorovChentsovIndexSet 3 δ) ≃ₜ ↥Γ)
    (he : ∀ r, (e r).1.1 = (-T + 2 * T * r.1 3, -K + 2 * K * r.1 0,
            -T + 2 * T * r.1 4, -K + 2 * K * r.1 1) ∧ (e r).1.2 = -B + 2 * B * r.1 2)
    (f : ↥Γ → ℝ) :
    endpointInverseTemperatureHolderSeminorm α γ η Γ f ≤
      ⨆ (r : ↥(kolmogorovChentsovIndexSet 3 δ)) (s : ↥(kolmogorovChentsovIndexSet 3 δ)) (_ : r ≠ s),
        ENNReal.ofReal (|f (e s) - f (e r)| / ∑ i, |s.1 i - r.1 i| ^ (![γ, γ, η, α, α] i)) := by
  -- Pull each distinct pair back through the chart.
  unfold endpointInverseTemperatureHolderSeminorm
  refine iSup_le fun a => iSup_le fun b => iSup_le fun hab => ?_
  have hrs : e.symm b ≠ e.symm a := fun h => hab (e.symm.injective h).symm
  refine le_iSup_of_le (e.symm b) (le_iSup_of_le (e.symm a) (le_iSup_of_le hrs ?_))
  rw [e.apply_symm_apply, e.apply_symm_apply]
  apply ENNReal.ofReal_le_ofReal
  apply div_le_div_of_nonneg_left (abs_nonneg _) (kc_chart_den_pos _ hrs)
  set s := e.symm a
  set r := e.symm b
  have ha : e s = a := e.apply_symm_apply a
  have hb : e r = b := e.apply_symm_apply b
  -- Express each physical increment in the corresponding unit coordinate.
  have dt : a.1.1.2.2.1 - b.1.1.2.2.1 = 2 * T * (s.1 4 - r.1 4) := by
    rw [← ha, ← hb, (he s).1, (he r).1]; ring
  have ds : a.1.1.1 - b.1.1.1 = 2 * T * (s.1 3 - r.1 3) := by
    rw [← ha, ← hb, (he s).1, (he r).1]; ring
  have dx : a.1.1.2.2.2 - b.1.1.2.2.2 = 2 * K * (s.1 1 - r.1 1) := by
    rw [← ha, ← hb, (he s).1, (he r).1]; ring
  have dy : a.1.1.2.1 - b.1.1.2.1 = 2 * K * (s.1 0 - r.1 0) := by
    rw [← ha, ← hb, (he s).1, (he r).1]; ring
  have db : a.1.2 - b.1.2 = 2 * B * (s.1 2 - r.1 2) := by
    rw [← ha, ← hb, (he s).2, (he r).2]; ring
  -- Each affine scale enlarges its Hölder denominator term.
  rw [dt, ds, dx, dy, db, Fin.sum_univ_five]
  simp only [Matrix.cons_val]
  have k4 := chart_le_abs_scale_rpow (a := s.1 4 - r.1 4) hT hα.le
  have k3 := chart_le_abs_scale_rpow (a := s.1 3 - r.1 3) hT hα.le
  have k1 := chart_le_abs_scale_rpow (a := s.1 1 - r.1 1) hK hγ.le
  have k0 := chart_le_abs_scale_rpow (a := s.1 0 - r.1 0) hK hγ.le
  have k2 := chart_le_abs_scale_rpow (a := s.1 2 - r.1 2) hB hη.le
  linarith

/-- The four-coordinate fixed-temperature chart controls the box Hölder seminorm
(`eq:fcases`, `prop:rncont`). -/
lemma holderSYTX_le_chart {T K α γ δ : ℝ} (hT : 1 ≤ 2 * T) (hK : 1 ≤ 2 * K)
    (hα : 0 < α) (hγ : 0 < γ) {Γ : Set (ℝ × ℝ × ℝ × ℝ)} (e : ↥(kolmogorovChentsovIndexSet 2 δ) ≃ₜ ↥Γ)
    (he : ∀ r, (e r).1 = (-T + 2 * T * r.1 2, -K + 2 * K * r.1 0,
            -T + 2 * T * r.1 3, -K + 2 * K * r.1 1))
    (f : ↥Γ → ℝ) :
    endpointHolderSeminorm α γ Γ f ≤
      ⨆ (r : ↥(kolmogorovChentsovIndexSet 2 δ)) (s : ↥(kolmogorovChentsovIndexSet 2 δ)) (_ : r ≠ s),
        ENNReal.ofReal (|f (e s) - f (e r)| / ∑ i, |s.1 i - r.1 i| ^ (![γ, γ, α, α] i)) := by
  -- Pull each distinct pair back through the chart.
  unfold endpointHolderSeminorm
  refine iSup_le fun a => iSup_le fun b => iSup_le fun hab => ?_
  have hrs : e.symm b ≠ e.symm a := fun h => hab (e.symm.injective h).symm
  refine le_iSup_of_le (e.symm b) (le_iSup_of_le (e.symm a) (le_iSup_of_le hrs ?_))
  rw [e.apply_symm_apply, e.apply_symm_apply]
  apply ENNReal.ofReal_le_ofReal
  apply div_le_div_of_nonneg_left (abs_nonneg _) (kc_chart_den_pos _ hrs)
  set s := e.symm a
  set r := e.symm b
  have ha : e s = a := e.apply_symm_apply a
  have hb : e r = b := e.apply_symm_apply b
  -- Express each physical increment in the corresponding unit coordinate.
  have dt : a.1.2.2.1 - b.1.2.2.1 = 2 * T * (s.1 3 - r.1 3) := by
    rw [← ha, ← hb, he s, he r]; ring
  have ds : a.1.1 - b.1.1 = 2 * T * (s.1 2 - r.1 2) := by
    rw [← ha, ← hb, he s, he r]; ring
  have dx : a.1.2.2.2 - b.1.2.2.2 = 2 * K * (s.1 1 - r.1 1) := by
    rw [← ha, ← hb, he s, he r]; ring
  have dy : a.1.2.1 - b.1.2.1 = 2 * K * (s.1 0 - r.1 0) := by
    rw [← ha, ← hb, he s, he r]; ring
  -- Each affine scale enlarges its Hölder denominator term.
  rw [dt, ds, dx, dy, Fin.sum_univ_four]
  simp only [Matrix.cons_val]
  have k3 := chart_le_abs_scale_rpow (a := s.1 3 - r.1 3) hT hα.le
  have k2 := chart_le_abs_scale_rpow (a := s.1 2 - r.1 2) hT hα.le
  have k1 := chart_le_abs_scale_rpow (a := s.1 1 - r.1 1) hK hγ.le
  have k0 := chart_le_abs_scale_rpow (a := s.1 0 - r.1 0) hK hγ.le
  linarith

end GreensCDRP
end
