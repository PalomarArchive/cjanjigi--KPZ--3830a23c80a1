module

public import KPZErgodicity.Main.Shape.GreenGridCellBorelCantelli
public import KPZErgodicity.Frozen.Main.GreenGrid.GreenSourceGridError
public import KPZErgodicity.Frozen.Main.GreenGrid.GreenTerminalGridError

@[expose] public section

namespace KPZErgodicity

open Set Filter MeasureTheory
open scoped Topology ENNReal

/-- The source-box error centered at the mean rate, using the carrier and scale of
`greenSourceGridError` (`lm:Z-grid`). -/
noncomputable def greenSourceCenteredGridError (z : PositiveGreenFunction) (a : ℝ)
    (S T V : ℕ+ → Set ℝ) (C M δ : ℝ) (n : ℕ+) : ℝ≥0∞ :=
  ENNReal.ofReal ((n : ℝ)⁻¹) * ⨆ p : ↥(greenSourceGridBox S T V C M δ n),
    ENNReal.ofReal |greenGridLogError z p.1 - (a + 1 / 24) *
      (p.1.1.2.2.1 - p.1.1.1)|

/-- The terminal-box error centered at the mean rate, using the carrier and scale of
`greenTerminalGridError` (`lm:Z-grid`). -/
noncomputable def greenTerminalCenteredGridError (z : PositiveGreenFunction) (a : ℝ)
    (S T V : ℕ+ → Set ℝ) (C M δ : ℝ) (n : ℕ+) : ℝ≥0∞ :=
  ENNReal.ofReal ((n : ℝ)⁻¹) * ⨆ p : ↥(greenTerminalGridBox S T V C M δ n),
    ENNReal.ofReal |greenGridLogError z p.1 - (a + 1 / 24) *
      (p.1.1.2.2.1 - p.1.1.1)|

private theorem centered_eq (z : PositiveGreenFunction)
    (p : ↥GreensCDRP.strictTimeOrderedQuadruples) (a : ℝ) :
    greenGridLogError z p - (a + 1 / 24) * (p.1.2.2.1 - p.1.1) =
      Real.log (GreensCDRP.normalizedGreen z.1 1 p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2.le) +
      Real.log (GreensCDRP.heat (p.1.2.2.1 - p.1.1) 0) - a * (p.1.2.2.1 - p.1.1) := by
  have hd : 0 < p.1.2.2.1 - p.1.1 := sub_pos.mpr p.2
  have hp : 0 < GreensCDRP.normalizedGreen z.1 1 p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2.le := z.2 ⟨(p.1.1, p.1.2.1, p.1.2.2.1, p.1.2.2.2), by change p.1.1 ≤ p.1.2.2.1; exact p.2.le⟩
  have hh := GreensCDRP.HeatKernel.heat_pos hd (p.1.2.2.2 - p.1.2.1)
  have hs : 0 < Real.sqrt (2 * Real.pi * (p.1.2.2.1 - p.1.1)) := Real.sqrt_pos.2 (by positivity)
  -- Split the heat logarithm into its diagonal and displacement parts.
  have hlog : Real.log (GreensCDRP.heat (p.1.2.2.1 - p.1.1) (p.1.2.2.2 - p.1.2.1)) =
      -Real.log (Real.sqrt (2 * Real.pi * (p.1.2.2.1 - p.1.1))) -
        (p.1.2.2.2 - p.1.2.1) ^ 2 / (2 * (p.1.2.2.1 - p.1.1)) := by
    rw [GreensCDRP.heat]
    simp only [Set.indicator_of_mem (show p.1.2.2.1 - p.1.1 ∈ Set.Ioi (0 : ℝ) from hd),
      mul_one, Real.log_mul (inv_ne_zero hs.ne') (Real.exp_ne_zero _), Real.log_inv, Real.log_exp]
    ring
  change Real.log (GreensCDRP.heat (p.1.2.2.1 - p.1.1) (p.1.2.2.2 - p.1.2.1) *
    GreensCDRP.normalizedGreen z.1 1 p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2.le) + _ + _ - _ = _
  rw [Real.log_mul hh.ne' hp.ne', hlog, GreensCDRP.log_heat_zero hd,
    Real.log_sqrt (by positivity : 0 ≤ 2 * Real.pi * (p.1.2.2.1 - p.1.1)),
    Real.log_mul (by positivity : 2 * Real.pi ≠ 0) hd.ne']
  ring

/-- The accepted floor-anchor and cell controls give the unknown-rate centered
`lm:Z-grid` errors on the same event for every positive free radius. -/
theorem green_unknown_centered_grid_control
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω) (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (S T V : ℕ+ → Set ℝ) (C δ : ℝ) (hC : 0 < C) (hδ : 0 < δ)
    (hcount : green_grid_polynomial_count S T V C δ)
    (htail : ∀ η : ℝ, 0 < η → ∃ A b : ℝ, 0 < A ∧ 0 < b ∧
      ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ (n : ℕ+), n₀ ≤ (n : ℕ) →
        ∀ d : Set.Ioi (0 : ℝ), 1 ≤ (d : ℝ) →
        (d : ℝ) ≤ 2 * (C + 2) * (n : ℝ) →
        P {ω | ∃ hz : green_positive (Z ω), η * (n : ℝ) <
          greenGridSpatialOscillation ⟨Z ω, hz⟩ d} ≤
            ENNReal.ofReal (A * Real.exp (-b * (n : ℝ)))) :
    ∃ m : Set.Ioi (0 : ℝ) → ℝ,
      (∀ d, GreensCDRP.normalized_green_mean_value P Z d (m d)) ∧
      ∃ a₀ : ℝ, IsLUB (Set.range (fun d : Set.Ioi (0 : ℝ) => m d / d.1)) a₀ ∧
        Tendsto (fun d : Set.Ioi (0 : ℝ) => m d / d.1)
          (Filter.comap Subtype.val atTop) (𝓝 a₀) ∧
        ∀ᵐ ω ∂P, ∃ hz : green_positive (Z ω), ∀ M : ℝ, 0 < M →
          Tendsto (greenSourceCenteredGridError ⟨Z ω, hz⟩ a₀ S T V C M δ) atTop (𝓝 0) ∧
          Tendsto (greenTerminalCenteredGridError ⟨Z ω, hz⟩ a₀ S T V C M δ) atTop (𝓝 0) := by
  obtain ⟨m, hm, a₀, hlub, hlim, ha⟩ :=
    green_unknown_centered_grid_anchor_control P W hW Z hZ S T V C δ hC hδ hcount
  refine ⟨m, hm, a₀, hlub, hlim, ?_⟩
  filter_upwards [ha, green_grid_cell_control P W hW Z hZ S T V C δ hC hcount htail] with ω ha hc
  obtain ⟨hz, ha⟩ := ha
  obtain ⟨_, hc⟩ := hc
  refine ⟨hz, fun M hM => ?_⟩
  -- Combine each floor estimate with its within-cell increment.
  have hbound (ε : ℝ) (hε : 0 < ε) : ∃ N : ℕ, ∀ n : ℕ+, N ≤ (n : ℕ) →
      (∀ p ∈ greenSourceGridBox S T V C M δ n,
        |greenGridLogError ⟨Z ω, hz⟩ p - (a₀ + 1 / 24) * (p.1.2.2.1 - p.1.1)| ≤ ε * (n : ℝ)) ∧
      (∀ p ∈ greenTerminalGridBox S T V C M δ n,
        |greenGridLogError ⟨Z ω, hz⟩ p - (a₀ + 1 / 24) * (p.1.2.2.1 - p.1.1)| ≤ ε * (n : ℝ)) := by
    obtain ⟨Na, hNa⟩ := ha M (ε / 2) hM (by positivity)
    obtain ⟨Nc, hNc⟩ := hc M (ε / 2) hM (by positivity)
    refine ⟨max Na Nc, fun n hn => ⟨?_, ?_⟩⟩
    · intro p hp
      rw [centered_eq]
      have h₁ := (hNa n ((le_max_left _ _).trans hn)).1 p hp
      have h₂ := (hNc n ((le_max_right _ _).trans hn)).1 p hp
      have htri := abs_add_le (Real.log (GreensCDRP.normalizedGreen (Z ω) 1
        p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2.le) - Real.log (GreensCDRP.normalizedGreen (Z ω) 1
        p.1.1 p.1.2.1 p.1.2.2.1 ((⌊p.1.2.2.2⌋ : ℤ) : ℝ) p.2.le))
        (Real.log (GreensCDRP.normalizedGreen (Z ω) 1 p.1.1 p.1.2.1 p.1.2.2.1
          ((⌊p.1.2.2.2⌋ : ℤ) : ℝ) p.2.le) + Real.log (GreensCDRP.heat (p.1.2.2.1 - p.1.1) 0) - a₀ * (p.1.2.2.1 - p.1.1))
      ring_nf at htri h₁ h₂ ⊢
      linarith only [h₁, h₂, htri]
    · intro p hp
      rw [centered_eq]
      have h₁ := (hNa n ((le_max_left _ _).trans hn)).2 p hp
      have h₂ := (hNc n ((le_max_right _ _).trans hn)).2 p hp
      have htri := abs_add_le (Real.log (GreensCDRP.normalizedGreen (Z ω) 1
        p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2.le) - Real.log (GreensCDRP.normalizedGreen (Z ω) 1
        p.1.1 ((⌊p.1.2.1⌋ : ℤ) : ℝ) p.1.2.2.1 p.1.2.2.2 p.2.le))
        (Real.log (GreensCDRP.normalizedGreen (Z ω) 1 p.1.1 ((⌊p.1.2.1⌋ : ℤ) : ℝ)
          p.1.2.2.1 p.1.2.2.2 p.2.le) + Real.log (GreensCDRP.heat (p.1.2.2.1 - p.1.1) 0) - a₀ * (p.1.2.2.1 - p.1.1))
      ring_nf at htri h₁ h₂ ⊢
      linarith only [h₁, h₂, htri]
  -- Apply the same supremum and scaling estimate to each box.
  constructor <;> apply ENNReal.tendsto_nhds_zero.2 <;> intro η hη
  all_goals
    obtain ⟨ε, _, hε, hεη⟩ := ENNReal.lt_iff_exists_real_btwn.1 hη
    obtain ⟨N, hN⟩ := hbound ε (ENNReal.ofReal_pos.1 hε)
    filter_upwards [eventually_atTop.2 ⟨⟨N + 1, by omega⟩, fun n hn => hN n (by change N + 1 ≤ (n : ℕ) at hn; omega)⟩] with n hn
    have hnpos : (0 : ℝ) < n := by exact_mod_cast n.pos
  · calc
      greenSourceCenteredGridError ⟨Z ω, hz⟩ a₀ S T V C M δ n ≤ ENNReal.ofReal ((n : ℝ)⁻¹) * ENNReal.ofReal (ε * n) := by
        apply mul_le_mul_right
        exact iSup_le fun p => ENNReal.ofReal_le_ofReal (hn.1 p p.2)
      _ = ENNReal.ofReal ε := by rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hnpos.le)]; congr 1; field_simp
      _ ≤ η := hεη.le
  · calc
      greenTerminalCenteredGridError ⟨Z ω, hz⟩ a₀ S T V C M δ n ≤ ENNReal.ofReal ((n : ℝ)⁻¹) * ENNReal.ofReal (ε * n) := by
        apply mul_le_mul_right
        exact iSup_le fun p => ENNReal.ofReal_le_ofReal (hn.2 p p.2)
      _ = ENNReal.ofReal ε := by rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hnpos.le)]; congr 1; field_simp
      _ ≤ η := hεη.le

/-- A supplied normalized mean with rate `-1/24` specializes the accepted
centered `lm:Z-grid` control to the literal frozen grid errors. -/
theorem green_grid_control_of_mean_rate
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω) (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (S T V : ℕ+ → Set ℝ) (C δ : ℝ) (hC : 0 < C) (hδ : 0 < δ)
    (hcount : green_grid_polynomial_count S T V C δ)
    (htail : ∀ η : ℝ, 0 < η → ∃ A b : ℝ, 0 < A ∧ 0 < b ∧
      ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ (n : ℕ+), n₀ ≤ (n : ℕ) →
        ∀ d : Set.Ioi (0 : ℝ), 1 ≤ (d : ℝ) →
        (d : ℝ) ≤ 2 * (C + 2) * (n : ℝ) →
        P {ω | ∃ hz : green_positive (Z ω), η * (n : ℝ) <
          greenGridSpatialOscillation ⟨Z ω, hz⟩ d} ≤
            ENNReal.ofReal (A * Real.exp (-b * (n : ℝ))))
    (m : Set.Ioi (0 : ℝ) → ℝ)
    (hm : ∀ d, GreensCDRP.normalized_green_mean_value P Z d (m d))
    (a : ℝ) (hlim : Tendsto (fun d : Set.Ioi (0 : ℝ) => m d / d.1)
      (Filter.comap Subtype.val atTop) (𝓝 a)) (ha : a = -1 / 24) :
    ∀ᵐ ω ∂P, ∃ hz : green_positive (Z ω), ∀ M : ℝ, 0 < M →
      Tendsto (greenSourceGridError ⟨Z ω, hz⟩ S T V C M δ) atTop (𝓝 0) ∧
      Tendsto (greenTerminalGridError ⟨Z ω, hz⟩ S T V C M δ) atTop (𝓝 0) := by
  obtain ⟨m₀, hm₀, a₀, _, hlim₀, hgrid⟩ :=
    green_unknown_centered_grid_control P W hW Z hZ S T V C δ hC hδ hcount htail
  -- The mean relation fixes each mean, and uniqueness fixes the limiting rate.
  have hm_eq : m₀ = m := by
    funext d
    exact (hm₀ d).2.2.trans (hm d).2.2.symm
  rw [hm_eq] at hlim₀
  have : NeBot (Filter.comap (Subtype.val : Set.Ioi (0 : ℝ) → ℝ) atTop) := by
    apply Filter.NeBot.comap_of_range_mem
    · infer_instance
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      exact ⟨⟨x, hx⟩, rfl⟩
  have hrate : a₀ = -1 / 24 := (tendsto_nhds_unique hlim₀ hlim).trans ha
  filter_upwards [hgrid] with ω hω
  obtain ⟨hz, hω⟩ := hω
  refine ⟨hz, fun M hM => ?_⟩
  have h := hω M hM
  -- At this rate the centering term vanishes in both literal suprema.
  have hzero : (-1 / 24 : ℝ) + 1 / 24 = 0 := by norm_num
  have hs : greenSourceCenteredGridError ⟨Z ω, hz⟩ (-1 / 24) S T V C M δ =
      greenSourceGridError ⟨Z ω, hz⟩ S T V C M δ := by
    funext n
    simp only [greenSourceCenteredGridError, greenSourceGridError, hzero, zero_mul, sub_zero]
  have ht : greenTerminalCenteredGridError ⟨Z ω, hz⟩ (-1 / 24) S T V C M δ =
      greenTerminalGridError ⟨Z ω, hz⟩ S T V C M δ := by
    funext n
    simp only [greenTerminalCenteredGridError, greenTerminalGridError, hzero, zero_mul, sub_zero]
  rw [hrate, hs, ht] at h
  exact h

end KPZErgodicity

end
