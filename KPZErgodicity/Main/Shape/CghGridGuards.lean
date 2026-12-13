module

public import GreensCDRP.KM.GreenConcentration
public import GreensCDRP.KM.GreenHeatReplacement
public import KPZErgodicity.Main.Shape.CghSpatialShift

@[expose] public section

/-! Endpoint estimates for `lm:Z-grid` and CGH `p.locreg`, at the unknown
Green mean rate. The mean witnesses precede every window parameter. -/

namespace KPZErgodicity

open MeasureTheory Filter
open scoped Topology ENNReal

private theorem slab_window_min_le (η C d : ℝ) (n : ℕ)
    (hη : 0 < η) (hC : 0 < C) (hd : 0 < d) (hn : 1 ≤ n)
    (hdu : d ≤ 2 * C * (n : ℝ)) :
    min (η ^ 2 / (4 * (2 * C + 1))) (η / 2) * (n : ℝ) ≤
      min ((η * (n : ℝ) / 2) ^ 2 / (⌈d⌉₊ : ℝ)) (η * (n : ℝ) / 2) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := zero_lt_one.trans_le hn1
  have hkpos : (0 : ℝ) < (⌈d⌉₊ : ℝ) := by exact_mod_cast Nat.ceil_pos.mpr hd
  have hK : 0 < 2 * C + 1 := by positivity
  have hk : (⌈d⌉₊ : ℝ) ≤ (2 * C + 1) * n := by
    have hceil := (Nat.ceil_lt_add_one hd.le).le
    nlinarith only [hceil, hdu, hn1]
  apply le_min
  · calc
      _ ≤ (η ^ 2 / (4 * (2 * C + 1))) * n :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) hnpos.le
      _ ≤ (η * (n : ℝ) / 2) ^ 2 / (⌈d⌉₊ : ℝ) := by
        apply (le_div_iff₀ hkpos).mpr
        have hm := mul_le_mul_of_nonneg_left hk
          (show 0 ≤ η ^ 2 / (4 * (2 * C + 1)) * (n : ℝ) by positivity)
        have he : (η ^ 2 / (4 * (2 * C + 1)) * (n : ℝ)) *
            ((2 * C + 1) * n) = (η * (n : ℝ) / 2) ^ 2 := by
          field_simp
          ring
        exact hm.trans_eq he
  · calc
      _ ≤ (η / 2) * n := mul_le_mul_of_nonneg_right (min_le_right _ _) hnpos.le
      _ = η * (n : ℝ) / 2 := by ring

/-- `women` and repaired `lm:Z-grid`: the physical logarithm with its
quadratic correction has an exponential tail throughout the duration window.
The literal mean, supremum and positive-duration limit determine the centre
before the error and window parameters are chosen. -/
theorem green_unknown_centered_point_tail
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z) :
    ∃ m : Set.Ioi (0 : ℝ) → ℝ,
      (∀ d, GreensCDRP.normalized_green_mean_value P Z d (m d)) ∧
      ∃ a₀ : ℝ,
        IsLUB (Set.range (fun d : Set.Ioi (0 : ℝ) => m d / d.1)) a₀ ∧
        Tendsto (fun d : Set.Ioi (0 : ℝ) => m d / d.1)
          (Filter.comap Subtype.val atTop) (𝓝 a₀) ∧
        ∀ η C d_star : ℝ, 0 < η → 0 < C → 0 < d_star →
          ∃ b : ℝ, 0 < b ∧ ∃ n₀ : ℕ, 1 ≤ n₀ ∧
            ∀ n : ℕ, n₀ ≤ n → ∀ p : GreensCDRP.strictTimeOrderedQuadruples,
              d_star ≤ p.1.2.2.1 - p.1.1 →
              p.1.2.2.1 - p.1.1 ≤ 2 * C * (n : ℝ) →
              P {ω | 0 < GreensCDRP.normalizedGreen (Z ω) 1
                  p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2.le ∧
                η * (n : ℝ) < |Real.log (GreensCDRP.normalizedGreen (Z ω) 1
                  p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2.le) +
                  Real.log (GreensCDRP.heat (p.1.2.2.1 - p.1.1) 0) -
                  a₀ * (p.1.2.2.1 - p.1.1)|} ≤
                ENNReal.ofReal (2 * Real.exp (-b * (n : ℝ))) := by
  obtain ⟨m, hm, a₀, hlub, hlim, hrecent⟩ :=
    GreensCDRP.green_log_mean_recentering_provider P W hW Z hZ
  obtain ⟨c, hc, hslab⟩ := GreensCDRP.green_log_slab_concentration_provider P W hW Z hZ
  refine ⟨m, hm, a₀, hlub, hlim, ?_⟩
  intro η C d_star hη hC hd_star
  let q := min (η ^ 2 / (4 * (2 * C + 1))) (η / 2)
  have hq : 0 < q := lt_min (by positivity) (by positivity)
  obtain ⟨N, hN⟩ := hrecent η C d_star hη hC hd_star
  refine ⟨c * q, mul_pos hc hq, max 1 N, le_max_left _ _, ?_⟩
  intro n hn p hdl hdu
  let d : Set.Ioi (0 : ℝ) := ⟨p.1.2.2.1 - p.1.1, sub_pos.mpr p.2⟩
  let root : GreensCDRP.strictTimeOrderedQuadruples := ⟨(0, 0, d.1, 0), d.2⟩
  have hn1 : 1 ≤ n := (le_max_left _ _).trans hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_lt_of_lt hn1)
  -- The two literal physical means coincide because each equals the same integral.
  obtain ⟨l, hl, hcenter⟩ := hN n ((le_max_right _ _).trans hn) d hdl hdu
  obtain ⟨l', hl', htail⟩ := hslab root
  have hmean : l' = l := hl'.2.2.trans hl.2.2.symm
  rw [hmean] at htail
  -- Transport only the normalized value, with the deterministic heat correction fixed.
  let E : Set ℝ := {r | 0 < r ∧ η * (n : ℝ) <
    |Real.log r + Real.log (GreensCDRP.heat d.1 0) - a₀ * d.1|}
  have hE : MeasurableSet E :=
    (measurableSet_lt measurable_const measurable_id).inter
      (measurableSet_lt measurable_const
        ((measurable_norm : Measurable (fun x : ℝ => |x|)).comp
          ((Real.measurable_log.add_const _).sub_const _)))
  have hlaw := GreensCDRP.isRnField_eval_root_identDistrib P W hW Z hZ
    p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 1 p.2
  change P ((fun ω => Z ω (⟨p.1, (show p.1.1 ≤ p.1.2.2.1 from p.2.le)⟩, 1)) ⁻¹' E) ≤ _
  rw [hlaw.measure_mem_eq hE]
  -- Positivity allows the physical logarithm to expand, preserving strict deviation.
  have hsubset : (fun ω => Z ω (⟨(0, 0, d.1, 0), d.2.le⟩, 1)) ⁻¹' E ⊆
      {ω | 0 < GreensCDRP.greenFunction (Z ω) 1 0 0 d.1 0 d.2 ∧
        η * (n : ℝ) / 2 < |Real.log
          (GreensCDRP.greenFunction (Z ω) 1 0 0 d.1 0 d.2) - l|} := by
    intro ω hω
    have hk := GreensCDRP.HeatKernel.heat_pos d.2 0
    have hp : 0 < GreensCDRP.normalizedGreen (Z ω) 1 0 0 d.1 0 d.2.le := hω.1
    have hexpand : Real.log (GreensCDRP.greenFunction (Z ω) 1 0 0 d.1 0 d.2) =
        Real.log (GreensCDRP.heat d.1 0) +
          Real.log (GreensCDRP.normalizedGreen (Z ω) 1 0 0 d.1 0 d.2.le) := by
      simp only [GreensCDRP.greenFunction, sub_zero, Real.log_mul hk.ne' hp.ne']
    refine ⟨by simpa only [GreensCDRP.greenFunction, sub_zero] using mul_pos hk hp, ?_⟩
    have htriangle := abs_add_le
      (Real.log (GreensCDRP.greenFunction (Z ω) 1 0 0 d.1 0 d.2) - l)
      (l - a₀ * d.1)
    have hdev : η * (n : ℝ) < |Real.log
        (GreensCDRP.greenFunction (Z ω) 1 0 0 d.1 0 d.2) - a₀ * d.1| := by
      rw [hexpand, add_comm]
      exact hω.2
    simp only [sub_add_sub_cancel] at htriangle
    linarith only [hdev, htriangle, hcenter, mul_pos hη hnpos]
  apply (measure_mono hsubset).trans
  apply (htail (η * (n : ℝ) / 2) (by positivity)).trans
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 2)
  apply Real.exp_le_exp.mpr
  have hmin := slab_window_min_le η C d n hη hC d.2 hn1 hdu
  simp only [root, sub_zero]
  dsimp only [q] at *
  nlinarith only [mul_le_mul_of_nonneg_left hmin hc.le]

/-- CGH `eq:Upsilon` and `women`: on the positive carrier the heat parabola
cancels exactly, with the unknown mean rate kept as a parameter. -/
theorem cgh_unknown_centered_height_eq_normalized_log (z : PositiveGreenFunction)
    (d : Set.Ioi (0 : ℝ)) (a₀ y : ℝ) :
    (d : ℝ) ^ (-(1 / 3 : ℝ)) *
        (narrowWedgeHeight z d ((d : ℝ) ^ (2 / 3 : ℝ) * y) - a₀ * d) + y ^ 2 / 2 =
      (d : ℝ) ^ (-(1 / 3 : ℝ)) *
        (Real.log (GreensCDRP.normalizedGreen z.1 1 0 0 d
          ((d : ℝ) ^ (2 / 3 : ℝ) * y) d.2.le) +
          Real.log (GreensCDRP.heat d 0) - a₀ * d) := by
  have hd : (d : ℝ) ≠ 0 := ne_of_gt d.2
  have hs : Real.sqrt (2 * Real.pi * (d : ℝ)) ≠ 0 :=
    (Real.sqrt_pos.mpr (mul_pos (mul_pos two_pos Real.pi_pos) d.2)).ne'
  have hz := z.2 ⟨(0, 0, (d : ℝ), (d : ℝ) ^ (2 / 3 : ℝ) * y), d.2.le⟩
  -- Expand the physical height on its positive carrier.
  change (d : ℝ) ^ (-(1 / 3 : ℝ)) *
    (Real.log (GreensCDRP.heat ((d : ℝ) - 0)
      ((d : ℝ) ^ (2 / 3 : ℝ) * y - 0) *
      GreensCDRP.normalizedGreen z.1 1 0 0 d
        ((d : ℝ) ^ (2 / 3 : ℝ) * y) d.2.le) - a₀ * d) + y ^ 2 / 2 = _
  simp only [sub_zero, GreensCDRP.normalizedGreen]
  rw [GreensCDRP.heat, Set.indicator_of_mem d.2, mul_one,
    Real.log_mul (mul_ne_zero (inv_ne_zero hs) (Real.exp_ne_zero _)) hz.ne',
    Real.log_mul (inv_ne_zero hs) (Real.exp_ne_zero _), Real.log_inv,
    Real.log_sqrt (mul_pos (mul_pos two_pos Real.pi_pos) d.2).le, Real.log_exp]
  rw [GreensCDRP.log_heat_zero d.2,
    Real.log_mul (mul_pos two_pos Real.pi_pos).ne' d.2.ne']
  -- The spatial scale makes the displaced heat cost exactly y²/2.
  have hscale : (d : ℝ) ^ (-(1 / 3 : ℝ)) * ((d : ℝ) ^ (2 / 3 : ℝ)) ^ 2 = d := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul d.2.le, ← Real.rpow_add d.2]
    norm_num
  have hcancel : (d : ℝ) ^ (-(1 / 3 : ℝ)) *
      (-(((d : ℝ) ^ (2 / 3 : ℝ) * y) ^ 2) / (2 * (d : ℝ))) + y ^ 2 / 2 = 0 := by
    rw [mul_pow]
    field_simp
    nlinarith only [hscale]
  linarith only [hcancel]

/-- CGH `eq:GEvent` and `p.locreg`, for repaired `lm:Z-grid`: the failure
of any of the four closed guards has an exponential bound, uniformly in the
scaled position and width. The centre is the same mean witness as in the
point-tail estimate, chosen before all window parameters. -/
theorem cgh_unknown_centered_grid_guard_fail_le
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z) :
    ∃ m : Set.Ioi (0 : ℝ) → ℝ,
      (∀ d, GreensCDRP.normalized_green_mean_value P Z d (m d)) ∧
      ∃ a₀ : ℝ,
        IsLUB (Set.range (fun d : Set.Ioi (0 : ℝ) => m d / d.1)) a₀ ∧
        Tendsto (fun d : Set.Ioi (0 : ℝ) => m d / d.1)
          (Filter.comap Subtype.val atTop) (𝓝 a₀) ∧
        ∀ η C d_star : ℝ, 0 < η → 0 < C → 1 ≤ d_star →
          ∃ b : ℝ, 0 < b ∧ ∃ n₀ : ℕ, 1 ≤ n₀ ∧
            ∀ n : ℕ, n₀ ≤ n → ∀ d : Set.Ioi (0 : ℝ),
              d_star ≤ d.1 → d.1 ≤ 2 * C * (n : ℝ) →
              ∀ a : Set.Ioc (0 : ℝ) 1, ∀ v : ℝ,
                P {ω | ∃ hz : green_positive (Z ω),
                  ∃ y ∈ ({v + (a : ℝ) - 2, v, v + (a : ℝ), v + 2} : Set ℝ),
                    η * (n : ℝ) / 4 < |(d : ℝ) ^ (-(1 / 3 : ℝ)) *
                      (narrowWedgeHeight ⟨Z ω, hz⟩ d ((d : ℝ) ^ (2 / 3 : ℝ) * y) -
                        a₀ * d) + y ^ 2 / 2|} ≤
                  ENNReal.ofReal (8 * Real.exp (-b * (n : ℝ))) := by
  obtain ⟨m, hm, a₀, hlub, hlim, hpoint⟩ := green_unknown_centered_point_tail P W hW Z hZ
  refine ⟨m, hm, a₀, hlub, hlim, ?_⟩
  intro η C d_star hη hC hd_star
  obtain ⟨b, hb, N, hN1, hN⟩ := hpoint (η / 4) C d_star
    (by positivity) hC (zero_lt_one.trans_le hd_star)
  refine ⟨b, hb, N, hN1, ?_⟩
  intro n hn d hdl hdu a v
  let E : ℝ → Set Ω := fun y => {ω | 0 < GreensCDRP.normalizedGreen (Z ω) 1 0 0 d
      ((d : ℝ) ^ (2 / 3 : ℝ) * y) d.2.le ∧
    η * (n : ℝ) / 4 < |Real.log (GreensCDRP.normalizedGreen (Z ω) 1 0 0 d
      ((d : ℝ) ^ (2 / 3 : ℝ) * y) d.2.le) +
      Real.log (GreensCDRP.heat d 0) - a₀ * d|}
  have hE (y : ℝ) : P (E y) ≤ ENNReal.ofReal (2 * Real.exp (-b * (n : ℝ))) := by
    have ht := hN n hn ⟨(0, 0, d.1, (d : ℝ) ^ (2 / 3 : ℝ) * y), d.2⟩
      (by simpa only [sub_zero] using hdl) (by simpa only [sub_zero] using hdu)
    simpa only [E, sub_zero, div_mul_eq_mul_div] using ht
  -- At duration at least one the positive scaling multiplier is at most one.
  have hd1 : (1 : ℝ) ≤ d := hd_star.trans hdl
  have hscalePos : 0 < (d : ℝ) ^ (-(1 / 3 : ℝ)) := Real.rpow_pos_of_pos d.2 _
  have hscaleLe : (d : ℝ) ^ (-(1 / 3 : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hd1 (by norm_num)
  have hsubset : {ω | ∃ hz : green_positive (Z ω),
      ∃ y ∈ ({v + (a : ℝ) - 2, v, v + (a : ℝ), v + 2} : Set ℝ),
        η * (n : ℝ) / 4 < |(d : ℝ) ^ (-(1 / 3 : ℝ)) *
          (narrowWedgeHeight ⟨Z ω, hz⟩ d ((d : ℝ) ^ (2 / 3 : ℝ) * y) -
            a₀ * d) + y ^ 2 / 2|} ⊆
      E (v + (a : ℝ) - 2) ∪ (E v ∪ (E (v + (a : ℝ)) ∪ E (v + 2))) := by
    rintro ω ⟨hz, y, hy, hdev⟩
    rw [cgh_unknown_centered_height_eq_normalized_log, abs_mul, abs_of_pos hscalePos] at hdev
    have hpointDev : ω ∈ E y := by
      refine ⟨hz _, hdev.trans_le ?_⟩
      exact mul_le_of_le_one_left (abs_nonneg _) hscaleLe
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    rcases hy with h | h | h | h
    · exact Or.inl (h ▸ hpointDev)
    · exact Or.inr (Or.inl (h ▸ hpointDev))
    · exact Or.inr (Or.inr (Or.inl (h ▸ hpointDev)))
    · exact Or.inr (Or.inr (Or.inr (h ▸ hpointDev)))
  -- The four literal endpoints are bounded separately; coincidences need no independence.
  calc
    _ ≤ P (E (v + (a : ℝ) - 2) ∪ (E v ∪ (E (v + (a : ℝ)) ∪ E (v + 2)))) :=
      measure_mono hsubset
    _ ≤ P (E (v + (a : ℝ) - 2)) + (P (E v) + (P (E (v + (a : ℝ))) + P (E (v + 2)))) :=
      (measure_union_le _ _).trans (add_le_add le_rfl
        ((measure_union_le _ _).trans (add_le_add le_rfl (measure_union_le _ _))))
    _ ≤ ENNReal.ofReal (2 * Real.exp (-b * (n : ℝ))) +
        (ENNReal.ofReal (2 * Real.exp (-b * (n : ℝ))) +
          (ENNReal.ofReal (2 * Real.exp (-b * (n : ℝ))) +
            ENNReal.ofReal (2 * Real.exp (-b * (n : ℝ))))) :=
      add_le_add (hE _) (add_le_add (hE _) (add_le_add (hE _) (hE _)))
    _ = ENNReal.ofReal (8 * Real.exp (-b * (n : ℝ))) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring

end KPZErgodicity
