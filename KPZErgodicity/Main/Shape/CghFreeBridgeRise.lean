module

public import PathLaws.BrownianBridgeGibbs.Estimates
public import PathLaws.BrownianBridgeGibbs.FirstHit
import Mathlib.Tactic

/-! Free-bridge rise at the upper dyadic approximations of a corrected first
hit, for CGH `p.locreg` and the reconstruction in KM-OUTLINE-INT, §2. -/

@[expose] public section

namespace KPZErgodicity

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

-- The same reference sample gives the centered bridge plus the affine chord.
private theorem bridge_upper_ge_half_of_le_chord
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun u w => w u) (W : Measure C(ℝ≥0, ℝ)))
    {d b : ℝ} (hdb : d < b) (y z : ℝ) (u : Set.Icc d b) (q : ℝ)
    (hq : q ≤ y + ((u : ℝ) - d) / (b - d) * (z - y)) :
    (1 / 2 : ℝ≥0∞) ≤
      (PathLaws.brownianBridgeLaw hdb y z W : Measure C(Set.Icc d b, ℝ))
        {p | q ≤ p u} := by
  have hzero : MeasurableSet {p : C(Set.Icc d b, ℝ) | 0 ≤ p u} :=
    measurableSet_le measurable_const (ContinuousMap.measurable_eval u)
  have hupper : MeasurableSet {p : C(Set.Icc d b, ℝ) | q ≤ p u} :=
    measurableSet_le measurable_const (ContinuousMap.measurable_eval u)
  apply (PathLaws.BrownianBridgeGibbs.brownianBridge_nonneg_ge_half W hW hdb u).trans
  change (W : Measure C(ℝ≥0, ℝ)).map _ _ ≤ (W : Measure C(ℝ≥0, ℝ)).map _ _
  rw [Measure.map_apply (PathLaws.measurable_brownianBridgePath hdb 0 0) hzero,
    Measure.map_apply (PathLaws.measurable_brownianBridgePath hdb y z) hupper]
  apply measure_mono
  intro w hw
  change 0 ≤ w ⟨(u : ℝ) - d, _⟩ - ((u : ℝ) - d) / (b - d) *
    w ⟨b - d, _⟩ + 0 + ((u : ℝ) - d) / (b - d) * (0 - 0) at hw
  change q ≤ w ⟨(u : ℝ) - d, _⟩ - ((u : ℝ) - d) / (b - d) *
    w ⟨b - d, _⟩ + y + ((u : ℝ) - d) / (b - d) * (z - y)
  simp only [sub_self, mul_zero, add_zero] at hw
  linarith only [hw, hq]

-- The endpoint guards leave a strict margin at the true corrected hit.
private theorem corrected_chord_at_hit
    (a x s y z v : ℝ) (ha : 0 < a) (haSmall : a ≤ 1 / 100)
    (hx : 0 ≤ x) (hxa : x ≤ a) (hs : 4 ≤ s)
    (hy : y ≤ s / 4) (hz : -s / 4 ≤ z + 2)
    (hhit : v + x ^ 2 / 2 = y + s * Real.sqrt a) :
    y + s * Real.sqrt a / 2 <
      v + ((a - x) / (2 - x)) * (z - v) + a ^ 2 / 2 := by
  let r := s * Real.sqrt a
  let α := (a - x) / (2 - x)
  have hd : 0 < 2 - x := by linarith only [hxa, haSmall]
  have hα0 : 0 ≤ α := div_nonneg (sub_nonneg.mpr hxa) hd.le
  have hαa : α ≤ a := by
    apply (div_le_iff₀ hd).mpr
    have hm := mul_nonneg ha.le (show 0 ≤ 1 - x by linarith only [hxa, haSmall])
    nlinarith only [hx, hm]
  have hr : 0 < r := mul_pos (by linarith only [hs]) (Real.sqrt_pos.mpr ha)
  have hrs : 0 ≤ r + s := by linarith only [hr, hs]
  have hends : v - z ≤ r + s := by
    dsimp [r]
    nlinarith only [hhit, hy, hz, hs, sq_nonneg x]
  have hdrop : α * (v - z) ≤ a * (r + s) :=
    (mul_le_mul_of_nonneg_left hends hα0).trans
      (mul_le_mul_of_nonneg_right hαa hrs)
  have hsq : x ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ hx hxa 2
  have hchord : y + r - a * (r + s) ≤
      v + α * (z - v) + a ^ 2 / 2 := by
    nlinarith only [hhit, hdrop, hsq]
  -- The small width makes the chord loss at most a quarter of the rise.
  have hsqrt : Real.sqrt a ≤ 1 / 10 :=
    (Real.sqrt_le_left (by norm_num)).mpr (by nlinarith only [haSmall])
  have hsmall : a + Real.sqrt a ≤ 1 / 4 := by linarith only [haSmall, hsqrt]
  have hloss : a * (r + s) = r * (a + Real.sqrt a) := by
    dsimp [r]
    have hm := congrArg (fun q : ℝ => s * q) (Real.sq_sqrt ha.le)
    nlinarith only [hm]
  have hquarter : a * (r + s) ≤ r / 4 := by
    rw [hloss]
    nlinarith only [mul_le_mul_of_nonneg_left hsmall hr.le]
  change y + r / 2 < v + α * (z - v) + a ^ 2 / 2
  linarith only [hchord, hquarter, hr]

/-- CGH `p.locreg`: along sufficiently fine upper dyadic roundings of a
strict corrected first hit, the free bridge on the actual interval from
the rounding to 2 has probability at least one half of retaining half the
rise at time `a`. The endpoint guards and parabolic correction follow
KM-OUTLINE-INT, §2. -/
theorem cgh_free_bridge_dyadic_rise_ge_half
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun u w => w u) (W : Measure C(ℝ≥0, ℝ)))
    (a : ℝ≥0) (ha : 0 < a) (haSmall : (a : ℝ) ≤ 1 / 100)
    (s : ℝ) (hs : 4 ≤ s) (h : C(ℝ, ℝ))
    (hzero : h 0 ≤ s / 4) (htwo : -s / 4 ≤ h 2 + 2) :
    let r := s * Real.sqrt (a : ℝ)
    let X : C(ℝ≥0, ℝ) :=
      ⟨fun u => h (u : ℝ) + (u : ℝ) ^ 2 / 2 - h 0, by fun_prop⟩
    let χ := PathLaws.BrownianBridgeGibbs.firstBarrierHit a 0 r X
    let c := fun n : ℕ => PathLaws.cappedDyadicCeil a n χ
    χ < a → ∀ᶠ n : ℕ in atTop,
      ∃ hc : c n < a,
        let h₂ : (c n : ℝ) < 2 := by
          have hn : (c n : ℝ) < (a : ℝ) := by exact_mod_cast hc
          linarith only [hn, haSmall]
        let u : Set.Icc (c n : ℝ) (2 : ℝ) :=
          ⟨a, by exact_mod_cast hc.le, by linarith⟩
        (1 / 2 : ℝ≥0∞) ≤
          (PathLaws.brownianBridgeLaw h₂ (h (c n : ℝ)) (h 2) W :
            Measure C(Set.Icc (c n : ℝ) (2 : ℝ), ℝ))
            {p | h 0 + r / 2 ≤ p u + (a : ℝ) ^ 2 / 2} := by
  intro r X χ c hstrict
  -- A strict censored hit is an actual hit, so closed-target attainment applies.
  obtain ⟨t, ht, he⟩ :=
    (PathLaws.BrownianBridgeGibbs.firstBarrierHit_le_iff a χ 0 r X hstrict).mp le_rfl
  have hactual : ∃ t ≤ a, X t = (0 : C(ℝ≥0, ℝ)) t + r :=
    ⟨t, ht.trans hstrict.le, he⟩
  have hhit := PathLaws.BrownianBridgeGibbs.firstBarrierHit_eq_barrier a 0 r X hactual
  have heq : h (χ : ℝ) + (χ : ℝ) ^ 2 / 2 = h 0 + r := by
    change h (χ : ℝ) + (χ : ℝ) ^ 2 / 2 - h 0 = 0 + r at hhit
    linarith only [hhit]
  have hχa : (χ : ℝ) ≤ (a : ℝ) := by exact_mod_cast hstrict.le
  have hmargin := corrected_chord_at_hit (a : ℝ) (χ : ℝ) s (h 0) (h 2)
    (h (χ : ℝ)) (show (0 : ℝ) < a from ha) haSmall χ.coe_nonneg hχa hs hzero htwo heq
  -- The corrected chord is continuous near this start since its duration is positive.
  have hden : 2 - (χ : ℝ) ≠ 0 := by linarith only [hχa, haSmall]
  have hcont : ContinuousAt (fun v : ℝ =>
      h v + (((a : ℝ) - v) / (2 - v)) * (h 2 - h v) + (a : ℝ) ^ 2 / 2)
      (χ : ℝ) := by
    exact ((h.continuous.continuousAt.add
      ((continuousAt_const.sub continuousAt_id).div
        (continuousAt_const.sub continuousAt_id) hden |>.mul
          (continuousAt_const.sub h.continuous.continuousAt))).add continuousAt_const)
  have hcvg : Tendsto c atTop (𝓝 χ) :=
    (PathLaws.BrownianBridgeGibbs.firstBarrierHit_dyadic a 0 r).2.2.2.2 X
  have hcvgReal : Tendsto (fun n => (c n : ℝ)) atTop (𝓝 (χ : ℝ)) :=
    NNReal.continuous_coe.continuousAt.tendsto.comp hcvg
  have hevent := (hcont.tendsto.comp hcvgReal).eventually_const_lt hmargin
  have hbelow : ∀ᶠ n in atTop, c n < a := hcvg.eventually_lt_const hstrict
  filter_upwards [hbelow, hevent] with n hn hchord
  refine ⟨hn, ?_⟩
  dsimp only
  let u : Set.Icc (c n : ℝ) (2 : ℝ) :=
    ⟨a, by exact_mod_cast hn.le, by linarith only [haSmall]⟩
  have hdb : (c n : ℝ) < 2 := by
    have hnReal : (c n : ℝ) < (a : ℝ) := by exact_mod_cast hn
    linarith only [hnReal, haSmall]
  change h 0 + r / 2 < h (c n : ℝ) +
    ((a - (c n : ℝ)) / (2 - (c n : ℝ))) * (h 2 - h (c n : ℝ)) +
      (a : ℝ) ^ 2 / 2 at hchord
  have hb := bridge_upper_ge_half_of_le_chord W hW hdb (h (c n : ℝ)) (h 2) u
    (h 0 + r / 2 - (a : ℝ) ^ 2 / 2) (by
      change _ ≤ h (c n : ℝ) + ((a - (c n : ℝ)) / (2 - (c n : ℝ))) * (h 2 - h (c n : ℝ))
      linarith only [hchord])
  have hset : {p : C(Set.Icc (c n : ℝ) (2 : ℝ), ℝ) |
      h 0 + r / 2 - (a : ℝ) ^ 2 / 2 ≤ p u} =
      {p | h 0 + r / 2 ≤ p u + (a : ℝ) ^ 2 / 2} := by
    ext p
    exact sub_le_iff_le_add
  rw [hset] at hb
  exact hb

end KPZErgodicity
