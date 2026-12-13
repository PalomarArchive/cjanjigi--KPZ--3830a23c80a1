module

public import KPZErgodicity.Main.Green.GreenRateCalibrationFromGrid
public import KPZErgodicity.Main.Shape.GreenShapeUpperTransfer
public import KPZErgodicity.Frozen.Main.GreenShape.GreenExpandingBoxError

@[expose] public section

namespace KPZErgodicity

open Set Filter MeasureTheory
open scoped Topology ENNReal

private theorem grid_error_mono (z : PositiveGreenFunction) (S T V : ℕ+ → Set ℝ)
    (C D M δ : ℝ) (hCD : C ≤ D) (n : ℕ+) :
    greenSourceGridError z S T V C M δ n ≤ greenSourceGridError z S T V D M δ n ∧
    greenTerminalGridError z S T V C M δ n ≤ greenTerminalGridError z S T V D M δ n := by
  -- Enlarge the triple box and embed each index of the two suprema.
  have hn : 0 ≤ (n : ℝ) := by positivity
  have hmul : C * (n : ℝ) ≤ D * (n : ℝ) := mul_le_mul_of_nonneg_right hCD hn
  have hbox : ∀ p, p ∈ GreensCDRP.timeSpaceTripleGapBox (C * (n : ℝ)) (C * (n : ℝ)) δ →
      p ∈ GreensCDRP.timeSpaceTripleGapBox (D * (n : ℝ)) (D * (n : ℝ)) δ := by
    intro p hp
    rcases hp with ⟨ho, hs, ht, hx, hg⟩
    exact ⟨ho, ⟨le_trans (neg_le_neg hmul) hs.1, hs.2.trans hmul⟩,
      ⟨le_trans (neg_le_neg hmul) ht.1, ht.2.trans hmul⟩,
      ⟨le_trans (neg_le_neg hmul) hx.1, hx.2.trans hmul⟩, hg⟩
  constructor
  · unfold greenSourceGridError
    gcongr
    exact iSup_le fun p => le_iSup_of_le ⟨p.1, ⟨p.2.1, p.2.2.1, p.2.2.2.1,
      hbox _ p.2.2.2.2.1, p.2.2.2.2.2⟩⟩ le_rfl
  · unfold greenTerminalGridError
    gcongr
    exact iSup_le fun p => le_iSup_of_le ⟨p.1, ⟨p.2.1, p.2.2.1, p.2.2.2.1,
      hbox _ p.2.2.2.2.1, p.2.2.2.2.2⟩⟩ le_rfl

private theorem corner_error_eq (z : PositiveGreenFunction)
    (p : ↥GreensCDRP.strictTimeOrderedQuadruples) :
    greenGridLogError z p =
      Real.log (GreensCDRP.normalizedGreen z.1 1 p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2.le) +
      Real.log (GreensCDRP.heat (p.1.2.2.1 - p.1.1) 0) +
      (p.1.2.2.1 - p.1.1) / 24 := by
  convert green_centered_grid_error_eq z p (-1 / 24) using 1 <;> ring

/-- The numerical reference tail and an upper transfer give the sharp Green
shape via the accepted `green_shape_lower_transfer_ae` (`lm:Z-grid`, `thm:Z-cont`). -/
theorem green_shape_of_reference_tail_and_upper
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω) (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (htail : ∀ C : ℝ, 0 < C → ∀ η : ℝ, 0 < η → ∃ A b : ℝ, 0 < A ∧ 0 < b ∧
      ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ (n : ℕ+), n₀ ≤ (n : ℕ) →
        ∀ d : Set.Ioi (0 : ℝ), 1 ≤ (d : ℝ) →
        (d : ℝ) ≤ 2 * (C + 2) * (n : ℝ) →
        P {ω | ∃ hz : green_positive (Z ω), η * (n : ℝ) <
          greenGridSpatialOscillation ⟨Z ω, hz⟩ d} ≤
            ENNReal.ofReal (A * Real.exp (-b * (n : ℝ))))
    (hupperTransfer : ∀ᵐ ω ∂P, ∃ hz : green_positive (Z ω),
      (∀ C M : ℝ, 0 < C → 0 < M → ∀ η : ℝ, 0 < η →
        (∀ᶠ n : ℕ+ in atTop, greenSourceGridError ⟨Z ω, hz⟩
          greenUpperTimeMesh greenUpperTimeMesh greenUpperSpaceMesh C M (1 / 4) n ≤
          ENNReal.ofReal η) ∧
        (∀ᶠ n : ℕ+ in atTop, greenTerminalGridError ⟨Z ω, hz⟩
          greenUpperTimeMesh greenUpperTimeMesh greenUpperSpaceMesh C M (1 / 4) n ≤
          ENNReal.ofReal η)) →
      ∀ C : ℝ, 0 < C → ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ+ in atTop,
        ∀ p : ↥(greenExpandingBox C n), greenShapeLogError ⟨Z ω, hz⟩ p.1 ≤ ε * (n : ℝ)) :
    ∀ᵐ ω ∂P, ∃ hz : green_positive (Z ω), ∀ C : ℝ, 0 < C →
      Tendsto (greenExpandingBoxError ⟨Z ω, hz⟩ C) atTop (𝓝 0) := by
  -- Calibrate the actual normalized mean using the reference tail at radius one.
  obtain ⟨m, hm, _, hlim⟩ :=
    normalized_green_rate_eq_neg_one_div_twenty_four_of_reference_tail P W hW Z hZ
      (htail 1 (by norm_num))
  have hlower (R : ℕ) := green_grid_control_of_mean_rate P W hW Z hZ
    greenLowerTimeMesh greenLowerTimeMesh greenLowerSpaceMesh (R + 1) (1 / 2)
    (by positivity) (by norm_num) (green_lower_mesh_polynomial_count _ _)
    (htail (R + 1) (by positivity)) m hm (-1 / 24) hlim rfl
  have hupper (R : ℕ) := green_grid_control_of_mean_rate P W hW Z hZ
    greenUpperTimeMesh greenUpperTimeMesh greenUpperSpaceMesh (R + 1) (1 / 4)
    (by positivity) (by norm_num) (green_upper_mesh_polynomial_count _ _)
    (htail (R + 1) (by positivity)) m hm (-1 / 24) hlim rfl
  -- Identify the corner rate from uniqueness of the normalized mean and its limit.
  obtain ⟨m₀, hm₀, a₀, _, hlim₀, hcorner⟩ :=
    green_unknown_centered_corner_control P W hW Z hZ
  have hmeq : m₀ = m := by
    funext d
    exact (hm₀ d).2.2.trans (hm d).2.2.symm
  rw [hmeq] at hlim₀
  have : NeBot (Filter.comap (Subtype.val : Set.Ioi (0 : ℝ) → ℝ) atTop) := by
    apply Filter.NeBot.comap_of_range_mem
    · infer_instance
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      exact ⟨⟨x, hx⟩, rfl⟩
  have hrate : a₀ = -1 / 24 := tendsto_nhds_unique hlim₀ hlim
  -- The integer radii form a countable common event for both mesh laws.
  filter_upwards [ae_all_iff.2 hlower, ae_all_iff.2 hupper, hcorner,
    green_shape_lower_transfer_ae P W hW Z hZ,
    hupperTransfer] with ω hL hU hc hlo hup
  obtain ⟨hz, hlo⟩ := hlo
  obtain ⟨_, hup⟩ := hup
  obtain ⟨_, hc⟩ := hc
  have hgrids (S T V : ℕ+ → Set ℝ) (δ : ℝ)
      (h : ∀ R : ℕ, ∃ hz : green_positive (Z ω), ∀ M : ℝ, 0 < M →
        Tendsto (greenSourceGridError ⟨Z ω, hz⟩ S T V (R + 1) M δ) atTop (𝓝 0) ∧
        Tendsto (greenTerminalGridError ⟨Z ω, hz⟩ S T V (R + 1) M δ) atTop (𝓝 0)) :
      ∀ C M : ℝ, 0 < C → 0 < M →
        Tendsto (greenSourceGridError ⟨Z ω, hz⟩ S T V C M δ) atTop (𝓝 0) ∧
        Tendsto (greenTerminalGridError ⟨Z ω, hz⟩ S T V C M δ) atTop (𝓝 0) := by
    intro C M _ hM
    -- Bound each real-radius supremum by one on a larger integer-radius box.
    obtain ⟨R, hR⟩ := exists_nat_gt C
    obtain ⟨_, hs, ht⟩ := h R |>.imp (fun _ hh => hh M hM)
    have hCR : C ≤ (R : ℝ) + 1 := by linarith
    constructor <;> apply ENNReal.tendsto_nhds_zero.2 <;> intro ε hε
    · filter_upwards [(ENNReal.tendsto_nhds_zero.1 hs) ε hε] with n hn
      exact (grid_error_mono _ _ _ _ _ _ _ _ hCR n).1.trans hn
    · filter_upwards [(ENNReal.tendsto_nhds_zero.1 ht) ε hε] with n hn
      exact (grid_error_mono _ _ _ _ _ _ _ _ hCR n).2.trans hn
  have hLG := hgrids _ _ _ _ hL
  have hUG := hgrids _ _ _ _ hU
  have hcorn : ∀ D : ℝ, 0 < D → ∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ+ in atTop,
      ∀ p : ↥GreensCDRP.strictTimeOrderedQuadruples,
        p.1 ∈ greenGridCorners greenLowerTimeMesh greenLowerTimeMesh greenLowerSpaceMesh D (1 / 2) n →
        |greenGridLogError ⟨Z ω, hz⟩ p| ≤ η * (n : ℝ) := by
    intro D hD η hη
    obtain ⟨N, hN⟩ := hc D (1 / 2) η hD (by norm_num) hη
    filter_upwards [eventually_ge_atTop (⟨N + 1, by omega⟩ : ℕ+)] with n hn p hp
    obtain ⟨hst, _, hb⟩ := hN n (by change N + 1 ≤ (n : ℕ) at hn; omega) p.1 (Or.inl hp)
    rw [hrate] at hb
    rw [corner_error_eq]
    convert hb using 1; ring_nf
  have hlo' := hlo (fun D hD => hLG D D hD hD) hcorn
  have hup' := hup (by
    intro C M hC hM η hη
    exact ⟨(hUG C M hC hM).1.eventually_le_const (ENNReal.ofReal_pos.mpr hη),
      (hUG C M hC hM).2.eventually_le_const (ENNReal.ofReal_pos.mpr hη)⟩)
  -- The two transfers bound the absolute error, including diagonal times.
  refine ⟨hz, fun C hC => ENNReal.tendsto_nhds_zero.2 ?_⟩
  intro ε hε
  obtain ⟨η, _, hη, hηε⟩ := ENNReal.lt_iff_exists_real_btwn.1 hε
  have hηpos : 0 < η := ENNReal.ofReal_pos.1 hη
  filter_upwards [hlo' C hC η hηpos, hup' C hC η hηpos] with n hlow hupp
  have hn : 0 < (n : ℝ) := by exact_mod_cast n.pos
  calc
    greenExpandingBoxError ⟨Z ω, hz⟩ C n ≤ ENNReal.ofReal ((n : ℝ)⁻¹) * ENNReal.ofReal (η * n) := by
      apply mul_le_mul_right
      exact iSup_le fun p => ENNReal.ofReal_le_ofReal (abs_le.mpr ⟨by simpa only [neg_mul] using hlow p, hupp p⟩)
    _ = ENNReal.ofReal η := by rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hn.le)]; congr 1; field_simp
    _ ≤ ε := hηε.le

/-- The numerical reference tail gives the sharp Green shape through the
accepted grid controls and transfers (`lm:Z-grid`, `thm:Z-cont`). -/
theorem green_shape_of_reference_tail
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω) (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (htail : ∀ C : ℝ, 0 < C → ∀ η : ℝ, 0 < η → ∃ A b : ℝ, 0 < A ∧ 0 < b ∧
      ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ (n : ℕ+), n₀ ≤ (n : ℕ) →
        ∀ d : Set.Ioi (0 : ℝ), 1 ≤ (d : ℝ) →
        (d : ℝ) ≤ 2 * (C + 2) * (n : ℝ) →
        P {ω | ∃ hz : green_positive (Z ω), η * (n : ℝ) <
          greenGridSpatialOscillation ⟨Z ω, hz⟩ d} ≤
            ENNReal.ofReal (A * Real.exp (-b * (n : ℝ)))) :
    ∀ᵐ ω ∂P, ∃ hz : green_positive (Z ω), ∀ C : ℝ, 0 < C →
      Tendsto (greenExpandingBoxError ⟨Z ω, hz⟩ C) atTop (𝓝 0) := by
  -- Apply the assembly to the accepted upper transfer.
  exact green_shape_of_reference_tail_and_upper P W hW Z hZ htail
    (green_shape_upper_transfer_ae P W hW Z hZ)

end KPZErgodicity

end
