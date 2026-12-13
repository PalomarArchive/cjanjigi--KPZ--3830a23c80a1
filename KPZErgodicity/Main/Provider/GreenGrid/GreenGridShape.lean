module

public import KPZErgodicity.Main.Shape.GreenGridCenteredAssembly
public import KPZErgodicity.Main.Shape.GreenReferenceTailFromCgh
public import KPZErgodicity.Frozen.Main.CGHLocalRegularity.CghLocalRegularity
public import KPZErgodicity.Frozen.Main.Green.NormalizedGreenRateEqNegOneDivTwentyFour
public import KPZErgodicity.Frozen.Main.GreenGrid.GreenGridNoAccumulation
public import KPZErgodicity.Frozen.Main.GreenGrid.GreenGridPolynomialCount
public import KPZErgodicity.Frozen.Main.GreenGrid.GreenSourceGridError
public import KPZErgodicity.Frozen.Main.GreenGrid.GreenTerminalGridError
public import KPZErgodicity.Frozen.Main.GreenGrid.GreenPositive

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal NNReal

namespace KPZErgodicity

-- The grid estimate needs only polynomial count; keep the three approved premises in the exact type.
set_option linter.unusedVariables false in
/-- The exact three-grid Green shape bound follows from the accepted grid control
and `cgh_local_regularity`. Sources: `lm:Z-grid` and KM-E5. -/
theorem green_grid_shape_provider
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω) (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (S T V : ℕ+ → Set ℝ)
    (hS : ∀ n : ℕ+, green_grid_no_accumulation (S n))
    (hT : ∀ n : ℕ+, green_grid_no_accumulation (T n))
    (hV : ∀ n : ℕ+, green_grid_no_accumulation (V n))
    (C δ : ℝ) (hC : 0 < C) (hδ : 0 < δ)
    (hcount : green_grid_polynomial_count S T V C δ) :
    ∀ᵐ ω ∂P, ∃ hz : green_positive (Z ω), ∀ M : ℝ, 0 < M →
      Tendsto (greenTerminalGridError ⟨Z ω, hz⟩ S T V C M δ) atTop (𝓝 0) ∧
      Tendsto (greenSourceGridError ⟨Z ω, hz⟩ S T V C M δ) atTop (𝓝 0) := by
  -- Calibrate the normalized mean and its real-duration limit on the original field.
  obtain ⟨m, hm, hlub, hlim⟩ :=
    normalized_green_rate_eq_neg_one_div_twenty_four P W hW Z hZ
  obtain ⟨m', hm', a, ha, _, hguard⟩ :=
    cgh_unknown_centered_version_guard_fail_le P W hW Z hZ
  -- The literal mean and its least upper bound uniquely fix the guard centering.
  have hmean : m' = m := by
    funext d
    exact (hm' d).2.2.trans (hm d).2.2.symm
  rw [hmean] at ha
  have ha' : a = -(1 : ℝ) / 24 := ha.unique hlub
  subst a
  obtain ⟨c₁, c₂, hc₁, hc₂, hcgh⟩ := cgh_local_regularity P W hW Z hZ
  -- Combine exact CGH at the grid width with the four-point guard estimate.
  have htailC : ∀ η : ℝ, 0 < η → ∃ A b : ℝ, 0 < A ∧ 0 < b ∧
      ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ (n : ℕ+), n₀ ≤ (n : ℕ) →
        ∀ d : Set.Ioi (0 : ℝ), 1 ≤ (d : ℝ) →
        (d : ℝ) ≤ 2 * (C + 2) * (n : ℝ) →
        P {ω | ∃ hz : green_positive (Z ω), η * (n : ℝ) <
          greenGridSpatialOscillation ⟨Z ω, hz⟩ d} ≤
            ENNReal.ofReal (A * Real.exp (-b * (n : ℝ))) := by
    intro η hη
    obtain ⟨b, hb, N, hN, hpoint⟩ :=
      hguard η (C + 2) 1 hη (by linarith) le_rfl
    obtain ⟨N', hN'⟩ := exists_nat_ge (4 / η)
    refine ⟨c₁ + 8, min (c₂ * η ^ 2) b, by positivity,
      lt_min (by positivity) hb, max N N', hN.trans (le_max_left _ _), ?_⟩
    intro n hn d hd hdu
    have hnN : N ≤ (n : ℕ) := (le_max_left _ _).trans hn
    have hnreal : 1 ≤ (n : ℝ) := by exact_mod_cast hN.trans hnN
    have hnN' : (N' : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (le_max_right N N').trans hn
    have hs : 4 ≤ η * (n : ℝ) := by
      simpa only [mul_comm] using (div_le_iff₀ hη).mp (hN'.trans hnN')
    let s : ℝ≥0 := ⟨η * (n : ℝ), by positivity⟩
    let ε := cghGridEpsilon d hd
    obtain ⟨H, _, hactual⟩ := cgh_unknown_centered_measurable_profile P W hW Z hZ d (-(1 : ℝ) / 24)
    -- Split the reference event into a guarded oscillation and guard failure.
    have hsplit := cgh_centered_reference_event_le P Z d hd (-(1 : ℝ) / 24) s H hactual
    have hgood : P ({ω | |H ω ((ε : ℝ) - 2) + ((ε : ℝ) - 2) ^ 2 / 2| ≤ (s : ℝ) / 4 ∧
        |H ω 0 + 0 ^ 2 / 2| ≤ (s : ℝ) / 4 ∧
        |H ω ε + (ε : ℝ) ^ 2 / 2| ≤ (s : ℝ) / 4 ∧
        |H ω 2 + 2 ^ 2 / 2| ≤ (s : ℝ) / 4} ∩
        {ω | (s : ℝ) * Real.sqrt (ε : ℝ) ≤
          sSup ((fun v => |(H ω v + v ^ 2 / 2) - (H ω 0 + 0 ^ 2 / 2)|) ''
            Set.Icc 0 (ε : ℝ))}) ≤ P (cghLocalFluctuationEvent Z d ε s 0) := by
      apply measure_mono_ae
      filter_upwards [hactual] with ω ⟨hz, heq⟩ hω
      -- The calibrated profile is exactly the parabolic height on this event.
      have hprofile (v : ℝ) : H ω v + v ^ 2 / 2 = cghParabolicHeight ⟨Z ω, hz⟩ d v := by
        rw [heq v]
        simp only [cghParabolicHeight, cghScaledHeight, one_mul]
        ring
      rcases hω with ⟨⟨hg₁, hg₂, hg₃, hg₄⟩, hosc⟩
      refine ⟨hz, ?_, ?_⟩
      · simpa only [Set.mem_ofPred_eq, cghLocalOscillation, zero_add, ← hprofile] using hosc
      · change ∀ y ∈ ({(0 : ℝ) + (ε : ℝ) - 2, 0, 0 + (ε : ℝ), 0 + 2} : Set ℝ), _
        intro y hy
        simp only [zero_add, Set.mem_insert_iff, Set.mem_singleton_iff] at hy
        rcases hy with rfl | rfl | rfl | rfl
        · rw [← hprofile]; simpa only [neg_div] using abs_le.mp hg₁
        · rw [← hprofile]; simpa only [neg_div] using abs_le.mp hg₂
        · rw [← hprofile]; simpa only [neg_div] using abs_le.mp hg₃
        · rw [← hprofile]; simpa only [neg_div] using abs_le.mp hg₄
    have hg := hpoint (n : ℕ) hnN d hd hdu ε H hactual
    have ht := hsplit.trans (add_le_add hgood hg)
    have hc := hcgh ε d s hs 0
    -- Absorb both tails into one linear exponential using n ≥ 1.
    apply ht.trans
    apply (add_le_add hc le_rfl).trans
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hn2 : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    have hq : -c₂ * (η * (n : ℝ)) ^ 2 ≤ -(min (c₂ * η ^ 2) b) * (n : ℝ) := by
      have h₁ := mul_le_mul_of_nonneg_right (min_le_left (c₂ * η ^ 2) b) (show 0 ≤ (n : ℝ) by positivity)
      have h₂ := mul_le_mul_of_nonneg_left hn2 (show 0 ≤ c₂ * η ^ 2 by positivity)
      nlinarith only [h₁, h₂]
    have hl : -b * (n : ℝ) ≤ -(min (c₂ * η ^ 2) b) * (n : ℝ) := by
      have h := mul_le_mul_of_nonneg_right (min_le_right (c₂ * η ^ 2) b) (show 0 ≤ (n : ℝ) by positivity)
      linarith only [h]
    have hq' := Real.exp_le_exp.mpr hq
    have hl' := Real.exp_le_exp.mpr hl
    change c₁ * Real.exp (-c₂ * (η * (n : ℝ)) ^ 2) +
      8 * Real.exp (-b * (n : ℝ)) ≤ _
    nlinarith only [mul_nonneg hc₁.le (sub_nonneg.mpr hq'), hl']
  -- Apply the accepted `lm:Z-grid` control to the exact three meshes and gap.
  have hgrid := green_grid_control_of_mean_rate P W hW Z hZ S T V C δ hC hδ hcount
    htailC m hm (-1 / 24) hlim rfl
  -- The accepted control orders source before terminal; swap on its common event.
  filter_upwards [hgrid] with ω hω
  obtain ⟨hz, hω⟩ := hω
  refine ⟨hz, fun M hM => ?_⟩
  exact ⟨(hω M hM).2, (hω M hM).1⟩

end KPZErgodicity

end
