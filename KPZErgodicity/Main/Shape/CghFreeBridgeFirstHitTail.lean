module

public import KPZErgodicity.Main.Shape.CghFreeBridgeRise
public import KPZErgodicity.Main.Shape.CghFullWidthChords
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Tactic

/-! Quantitative chord margin for the CGH first-hit argument. -/

@[expose] public section

namespace KPZErgodicity

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

-- A centered Gaussian with variance bounded by a is sub-Gaussian at scale a.
private theorem gaussian_subgaussian {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : Ω → ℝ} (hX : HasGaussianLaw X μ)
    (hmean : (∫ ω, X ω ∂μ) = 0) (a : ℝ≥0)
    (hvar : Var[X; μ] ≤ a) : HasSubgaussianMGF X a μ := by
  -- Identify the law and bound its Gaussian moment-generating function.
  have hmap := hX.map_eq_gaussianReal
  rw [hmean] at hmap
  have hv : ((Var[X; μ]).toNNReal : ℝ) ≤ a := by
    rw [Real.coe_toNNReal _ (variance_nonneg X μ)]
    exact hvar
  have hg : HasSubgaussianMGF id a (gaussianReal 0 (Var[X; μ]).toNNReal) := by
    constructor
    · intro t
      exact integrable_exp_mul_gaussianReal t
    · intro t
      rw [mgf_id_gaussianReal]
      apply Real.exp_le_exp.mpr
      simp only [zero_mul, zero_add]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hv (sq_nonneg t)) (by norm_num)
  -- Transfer the bound from the Gaussian law back to the original sample.
  rw [← hmap] at hg
  simpa only [Function.id_comp] using HasSubgaussianMGF.of_map hX.aemeasurable hg

-- The bridge covariance bounds the one-point lower tail by its elapsed time.
private theorem centered_bridge_lower_tail
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun u w => w u) (W : Measure C(ℝ≥0, ℝ)))
    {d b : ℝ} (hdb : d < b) (u : Set.Icc d b)
    (a : ℝ≥0) (ha : (u : ℝ) - d ≤ a) (r : ℝ) (hr : 0 ≤ r) :
    (W : Measure C(ℝ≥0, ℝ))
      {w | PathLaws.brownianBridgePath hdb 0 0 w u ≤ -r} ≤
      ENNReal.ofReal (Real.exp (-(r ^ 2) / (2 * a))) := by
  -- The one-point bridge law is centered and its covariance gives its variance.
  let X := fun w : C(ℝ≥0, ℝ) => PathLaws.brownianBridgePath hdb 0 0 w u
  have hv := PathLaws.hasGaussianLaw_brownianBridgePath_eval hdb 0 0
    (W : Measure C(ℝ≥0, ℝ)) hW.toIsPreBrownianReal (fun _ : Unit => u)
  have hX : HasGaussianLaw X (W : Measure C(ℝ≥0, ℝ)) := hv.1.eval ()
  have hm : (∫ w, X w ∂(W : Measure C(ℝ≥0, ℝ))) = 0 := by
    simpa only [sub_self, mul_zero, add_zero] using (hv.2.1 ()).2
  have hc := hv.2.2 () ()
  have hvar : Var[X; (W : Measure C(ℝ≥0, ℝ))] ≤ a := by
    rw [← covariance_self hX.aemeasurable]
    change cov[X, X; (W : Measure C(ℝ≥0, ℝ))] = _ at hc
    rw [hc, min_self]
    have hp : 0 ≤ ((u : ℝ) - d) * ((u : ℝ) - d) / (b - d) :=
      div_nonneg (mul_self_nonneg _) (sub_nonneg.mpr hdb.le)
    linarith only [ha, hp]
  -- Apply the Chernoff bound to the negative bridge and transfer to ENNReal.
  have hsub := (gaussian_subgaussian hX hm a hvar).neg
  have ht := hsub.measure_ge_le hr
  apply (ofReal_measureReal (measure_ne_top _ _)).symm.le.trans
  apply ENNReal.ofReal_le_ofReal
  convert ht using 1
  congr 1
  ext w
  change X w ≤ -r ↔ r ≤ -X w
  constructor <;> intro hw <;> linarith only [hw]

/-- The endpoint guards in `cgh_free_bridge_dyadic_rise_ge_half` leave three
quarters of the corrected rise in the chord at the first hit. -/
theorem corrected_chord_at_hit_three_quarters
    (a x s y z v : ℝ) (ha : 0 < a) (haSmall : a ≤ 1 / 100)
    (hx : 0 ≤ x) (hxa : x ≤ a) (hs : 4 ≤ s)
    (hy : y ≤ s / 4) (hz : -s / 4 ≤ z + 2)
    (hhit : v + x ^ 2 / 2 = y + s * Real.sqrt a) :
    y + 3 * (s * Real.sqrt a) / 4 ≤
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
  change y + 3 * r / 4 ≤ v + α * (z - v) + a ^ 2 / 2
  linarith only [hchord, hquarter, hr]

-- A strict censored first hit is attained at the barrier.
private theorem corrected_first_hit_eq (a : ℝ≥0) (r : ℝ) (h : C(ℝ, ℝ)) :
    let X : C(ℝ≥0, ℝ) := ⟨fun u => h u + (u : ℝ)^2 / 2 - h 0, by fun_prop⟩
    let χ := PathLaws.BrownianBridgeGibbs.firstBarrierHit a 0 r X
    χ < a → h (χ : ℝ) + (χ : ℝ)^2 / 2 = h 0 + r := by
  intro X χ hstrict
  -- Recover an attained hit and evaluate the corrected path at the first hit.
  obtain ⟨t, ht, he⟩ :=
    (PathLaws.BrownianBridgeGibbs.firstBarrierHit_le_iff a χ 0 r X hstrict).mp le_rfl
  have hhit := PathLaws.BrownianBridgeGibbs.firstBarrierHit_eq_barrier a 0 r X
    ⟨t, ht.trans hstrict.le, he⟩
  change h (χ : ℝ) + (χ : ℝ)^2 / 2 - h 0 = 0 + r at hhit
  linarith only [hhit]

-- Continuity carries any strict chord margin to sufficiently fine dyadic caps.
private theorem corrected_chord_eventually (a : ℝ≥0) (ha₂ : (a : ℝ) < 2)
    (r q : ℝ) (h : C(ℝ, ℝ)) :
    let X : C(ℝ≥0, ℝ) := ⟨fun u => h u + (u : ℝ)^2 / 2 - h 0, by fun_prop⟩
    let χ := PathLaws.BrownianBridgeGibbs.firstBarrierHit a 0 r X
    let c := fun n : ℕ => PathLaws.cappedDyadicCeil a n χ
    χ < a → q < h (χ : ℝ) + (((a : ℝ) - χ) / (2 - χ)) * (h 2 - h χ) +
      (a : ℝ)^2 / 2 →
    ∀ᶠ n in atTop, c n < a ∧ q < h (c n : ℝ) +
      (((a : ℝ) - c n) / (2 - c n)) * (h 2 - h (c n : ℝ)) + (a : ℝ)^2 / 2 := by
  intro X χ c hstrict hmargin
  -- The chord is continuous at the hit and the capped roundings converge to it.
  have hχa : (χ : ℝ) ≤ a := by exact_mod_cast hstrict.le
  have hden : 2 - (χ : ℝ) ≠ 0 := by linarith only [hχa, ha₂]
  have hcont : ContinuousAt (fun v : ℝ =>
      h v + (((a : ℝ) - v) / (2 - v)) * (h 2 - h v) + (a : ℝ)^2 / 2) (χ : ℝ) := by
    exact ((h.continuous.continuousAt.add
      ((continuousAt_const.sub continuousAt_id).div
        (continuousAt_const.sub continuousAt_id) hden |>.mul
          (continuousAt_const.sub h.continuous.continuousAt))).add continuousAt_const)
  have hcvg : Tendsto c atTop (𝓝 χ) :=
    (PathLaws.BrownianBridgeGibbs.firstBarrierHit_dyadic a 0 r).2.2.2.2 X
  have hcvgReal : Tendsto (fun n => (c n : ℝ)) atTop (𝓝 (χ : ℝ)) :=
    NNReal.continuous_coe.continuousAt.tendsto.comp hcvg
  exact (hcvg.eventually_lt_const hstrict).and
    ((hcont.tendsto.comp hcvgReal).eventually_const_lt hmargin)

-- Translate a lower endpoint event to the centered Gaussian bridge.
private theorem bridge_lower_tail_of_chord
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun u w => w u) (W : Measure C(ℝ≥0, ℝ)))
    {d b : ℝ} (hdb : d < b) (u : Set.Icc d b) (y z q δ k : ℝ)
    (a : ℝ≥0) (ha : (u : ℝ) - d ≤ a) (hδ : 0 ≤ δ)
    (hchord : q + δ ≤ y + (((u : ℝ) - d) / (b - d)) * (z - y) + k) :
    (PathLaws.brownianBridgeLaw hdb y z W : Measure C(Set.Icc d b, ℝ))
      {p | p u + k ≤ q} ≤ ENNReal.ofReal (Real.exp (-(δ ^ 2) / (2 * a))) := by
  -- Map the endpoint event to the driving sample and subtract the affine chord.
  have hm : MeasurableSet {p : C(Set.Icc d b, ℝ) | p u + k ≤ q} :=
    measurableSet_le ((ContinuousMap.measurable_eval u).add measurable_const) measurable_const
  change (W : Measure C(ℝ≥0, ℝ)).map (PathLaws.brownianBridgePath hdb y z) _ ≤ _
  rw [Measure.map_apply (PathLaws.measurable_brownianBridgePath hdb y z) hm]
  have hsub : {w : C(ℝ≥0, ℝ) | PathLaws.brownianBridgePath hdb y z w u + k ≤ q} ⊆
      {w | PathLaws.brownianBridgePath hdb 0 0 w u ≤ -δ} := by
    intro w hw
    change w ⟨(u : ℝ) - d, _⟩ - ((u : ℝ) - d) / (b - d) *
      w ⟨b - d, _⟩ + y + ((u : ℝ) - d) / (b - d) * (z - y) + k ≤ q at hw
    change w ⟨(u : ℝ) - d, _⟩ - ((u : ℝ) - d) / (b - d) *
      w ⟨b - d, _⟩ + 0 + ((u : ℝ) - d) / (b - d) * (0 - 0) ≤ -δ
    simp only [sub_self, mul_zero, add_zero]
    linarith only [hw, hchord]
  exact (measure_mono hsub).trans (centered_bridge_lower_tail W hW hdb u a ha δ hδ)

/-- CGH `p.locreg`: after a strict first hit, the free bridge at a
falls below half the rise with Gaussian probability along sufficiently fine
capped dyadic upper roundings, under the endpoint guards of
`cgh_free_bridge_dyadic_rise_ge_half`. -/
theorem cgh_free_bridge_dyadic_first_hit_lower_tail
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
        (PathLaws.brownianBridgeLaw h₂ (h (c n : ℝ)) (h 2) W :
            Measure C(Set.Icc (c n : ℝ) (2 : ℝ), ℝ))
            {p | p u + (a : ℝ) ^ 2 / 2 < h 0 + r / 2} ≤
          ENNReal.ofReal (Real.exp (-(s ^ 2) / 128)) := by
  intro r X χ c hstrict
  -- The first hit is attained before the cap.
  have heq := corrected_first_hit_eq a r h hstrict
  have hχa : (χ : ℝ) ≤ (a : ℝ) := by exact_mod_cast hstrict.le
  have hr : 0 < r := mul_pos (by linarith only [hs]) (Real.sqrt_pos.mpr ha)
  have hmargin := corrected_chord_at_hit_three_quarters (a : ℝ) (χ : ℝ) s (h 0) (h 2)
    (h (χ : ℝ)) (show (0 : ℝ) < a from ha) haSmall χ.coe_nonneg hχa hs hzero htwo heq
  have hmargin' : h 0 + 5 * r / 8 < h (χ : ℝ) +
      (((a : ℝ) - χ) / (2 - χ)) * (h 2 - h χ) + (a : ℝ) ^ 2 / 2 := by
    linarith only [hmargin, hr]
  -- The strict margin persists at the dyadic caps.
  have hevent := corrected_chord_eventually a (by linarith only [haSmall]) r _ h hstrict hmargin'
  filter_upwards [hevent] with n hn
  obtain ⟨hn, hchord⟩ := hn
  refine ⟨hn, ?_⟩
  dsimp only
  let u : Set.Icc (c n : ℝ) (2 : ℝ) :=
    ⟨a, by exact_mod_cast hn.le, by linarith only [haSmall]⟩
  have hdb : (c n : ℝ) < 2 := by
    have hnReal : (c n : ℝ) < (a : ℝ) := by exact_mod_cast hn
    linarith only [hnReal, haSmall]
  change h 0 + 5 * r / 8 < h (c n : ℝ) +
    ((a - (c n : ℝ)) / (2 - (c n : ℝ))) * (h 2 - h (c n : ℝ)) +
      (a : ℝ) ^ 2 / 2 at hchord
  -- Enlarge the strict event to the closed event before applying the bridge tail.
  apply (measure_mono (show {p : C(Set.Icc (c n : ℝ) (2 : ℝ), ℝ) |
      p u + (a : ℝ)^2 / 2 < h 0 + r / 2} ⊆
      {p | p u + (a : ℝ)^2 / 2 ≤ h 0 + r / 2} from
      by intro p hp; change p u + (a : ℝ)^2 / 2 < h 0 + r / 2 at hp
         change p u + (a : ℝ)^2 / 2 ≤ h 0 + r / 2
         exact hp.le)).trans
  apply (bridge_lower_tail_of_chord W hW hdb u (h (c n : ℝ)) (h 2)
    (h 0 + r / 2) (r / 8) ((a : ℝ)^2 / 2) a
    (by change (a : ℝ) - (c n : ℝ) ≤ a; exact sub_le_self _ (c n).coe_nonneg)
    (by positivity) (by linarith only [hchord])).trans
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  dsimp only [r]
  have haReal : (0 : ℝ) < a := ha
  have hsqrt := Real.sq_sqrt haReal.le
  field_simp
  nlinarith only [hsqrt]

/-- The full-width first-hit chord bound in the uncorrected bridge coordinates,
as in `cgh_full_width_first_hit_chord` (CGH `p.locreg`). -/
theorem corrected_full_width_chord_at_hit
    (a x s y z v : ℝ) (ha : 0 < a) (ha1 : a ≤ 1)
    (hx : 0 ≤ x) (hxa : x ≤ a) (hs : 32 ≤ s)
    (hz : -s / 4 ≤ z + 2)
    (hhit : v + x ^ 2 / 2 = y + s * Real.sqrt a) :
    min (s / 4) (y + 3 * (s * Real.sqrt a) / 8) +
        (s * Real.sqrt a) / 32 ≤
      v + ((a - x) / (2 - x)) * (z - v) + a ^ 2 / 2 := by
  let α := (a - x) / (2 - x)
  have hd : 0 < 2 - x := by linarith only [hxa, ha1]
  have hα : 0 ≤ α := div_nonneg (sub_nonneg.mpr hxa) hd.le
  -- Apply the corrected-height chord bound at the actual hit.
  have hchord := cgh_full_width_first_hit_chord a x s y ha ha1 hx hxa hs
  dsimp only at hchord
  change min (s / 4) (y + 3 * (s * Real.sqrt a) / 8) +
      (s * Real.sqrt a) / 32 ≤
    (1 - α) * (y + s * Real.sqrt a) + α * (-s / 4) -
      (a - x) * (2 - a) / 2 at hchord
  have hend := mul_le_mul_of_nonneg_left hz hα
  -- The parabolic correction converts the corrected chord to the bridge chord.
  have hid : α * (2 - x) = a - x := by
    dsimp [α]
    exact div_mul_cancel₀ _ (ne_of_gt hd)
  have hmul := congrArg (fun t : ℝ => t * (x + 2)) hid
  have hhitmul := congrArg (fun t : ℝ => α * t) hhit
  change min (s / 4) (y + 3 * (s * Real.sqrt a) / 8) +
      (s * Real.sqrt a) / 32 ≤ v + α * (z - v) + a ^ 2 / 2
  nlinarith only [hchord, hend, hhit, hmul, hhitmul]

/-- CGH `p.locreg`: the full-width free bridge lower tail at strict dyadic caps. -/
theorem cgh_free_bridge_dyadic_first_hit_full_width_lower_tail
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun u w => w u) (W : Measure C(ℝ≥0, ℝ)))
    (a : ℝ≥0) (ha : 0 < a) (haSmall : (a : ℝ) ≤ 1)
    (s : ℝ) (hs : 32 ≤ s) (h : C(ℝ, ℝ))
    (htwo : -s / 4 ≤ h 2 + 2) :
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
        (PathLaws.brownianBridgeLaw h₂ (h (c n : ℝ)) (h 2) W :
            Measure C(Set.Icc (c n : ℝ) (2 : ℝ), ℝ))
            {p | p u + (a : ℝ) ^ 2 / 2 ≤ min (s / 4) (h 0 + 3 * r / 8)} ≤
          ENNReal.ofReal (Real.exp (-(s ^ 2) / 8192)) := by
  intro r X χ c hstrict
  -- The first hit is attained before the cap.
  have heq := corrected_first_hit_eq a r h hstrict
  have hχa : (χ : ℝ) ≤ (a : ℝ) := by exact_mod_cast hstrict.le
  have hr : 0 < r := mul_pos (by linarith only [hs]) (Real.sqrt_pos.mpr ha)
  have hmargin := corrected_full_width_chord_at_hit (a : ℝ) (χ : ℝ) s (h 0) (h 2)
    (h (χ : ℝ)) (show (0 : ℝ) < a from ha) haSmall χ.coe_nonneg hχa hs htwo heq
  have hmargin' : min (s / 4) (h 0 + 3 * r / 8) + r / 64 < h (χ : ℝ) +
      (((a : ℝ) - χ) / (2 - χ)) * (h 2 - h χ) + (a : ℝ) ^ 2 / 2 := by
    linarith only [hmargin, hr]
  -- The strict margin persists at the dyadic caps.
  have hevent := corrected_chord_eventually a (by linarith only [haSmall]) r _ h hstrict hmargin'
  filter_upwards [hevent] with n hn
  obtain ⟨hn, hchord⟩ := hn
  refine ⟨hn, ?_⟩
  dsimp only
  let u : Set.Icc (c n : ℝ) (2 : ℝ) :=
    ⟨a, by exact_mod_cast hn.le, by linarith only [haSmall]⟩
  have hdb : (c n : ℝ) < 2 := by
    have hnReal : (c n : ℝ) < (a : ℝ) := by exact_mod_cast hn
    linarith only [hnReal, haSmall]
  change min (s / 4) (h 0 + 3 * r / 8) + r / 64 < h (c n : ℝ) +
    ((a - (c n : ℝ)) / (2 - (c n : ℝ))) * (h 2 - h (c n : ℝ)) +
      (a : ℝ) ^ 2 / 2 at hchord
  -- The closed lower event transfers to the centered Gaussian bridge.
  apply (bridge_lower_tail_of_chord W hW hdb u (h (c n : ℝ)) (h 2)
    (min (s / 4) (h 0 + 3 * r / 8)) (r / 64) ((a : ℝ)^2 / 2) a
    (by change (a : ℝ) - (c n : ℝ) ≤ a; exact sub_le_self _ (c n).coe_nonneg)
    (by positivity) (by exact hchord.le)).trans
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  dsimp only [r]
  have haReal : (0 : ℝ) < a := ha
  have hsqrt := Real.sq_sqrt haReal.le
  field_simp
  nlinarith only [hsqrt]

end KPZErgodicity
