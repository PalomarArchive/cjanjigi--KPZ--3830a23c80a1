module

public import KPZErgodicity.Main.Green.StationaryMeanMoments

@[expose] public section

/-! # Mixed Green moments for bridge concentration

The mixed moment step toward fixed-gap bridge concentration uses
`GreensCDRP.exists_chaos_sum_abs_moment_bound_uniform` and the actual-field
identification in `GreensCDRP.IsNormalizedGreenField`.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace KPZErgodicity

/-- The same-sample mixed normalized Green moment has a uniform exponential
bound, a step toward fixed-gap bridge concentration. This uses
`GreensCDRP.exists_chaos_sum_abs_moment_bound_uniform` and
`GreensCDRP.IsNormalizedGreenField`. -/
theorem normalized_green_mixed_moment_exponential :
    ∃ C : ℝ, 0 < C ∧
      ∀ (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (W : GreensCDRP.SpaceTimeNoise Ω) (_hW : GreensCDRP.IsWhiteNoise P W)
        (Z : GreensCDRP.NormalizedGreenField Ω)
        (_hZ : GreensCDRP.IsNormalizedGreenField P W Z)
        (s₁ y₁ t₁ x₁ s₂ y₂ t₂ x₂ : ℝ) (h₁ : s₁ < t₁) (h₂ : s₂ < t₂),
        Integrable (fun ω =>
          Z ω (⟨(s₁, y₁, t₁, x₁), h₁.le⟩, 1) *
          Z ω (⟨(s₂, y₂, t₂, x₂), h₂.le⟩, 1)) P ∧
        (∫ ω, Z ω (⟨(s₁, y₁, t₁, x₁), h₁.le⟩, 1) *
          Z ω (⟨(s₂, y₂, t₂, x₂), h₂.le⟩, 1) ∂P) ≤
          C * Real.exp (C * ((t₁ - s₁) + (t₂ - s₂))) := by
  obtain ⟨A, hA, hmoment⟩ :=
    GreensCDRP.exists_chaos_sum_abs_moment_bound_uniform 2 (by norm_num)
  let C := max A 1
  have hAC : A ≤ C := le_max_left _ _
  have hC : 0 < C := hA.trans_le hAC
  refine ⟨C, hC, ?_⟩
  intro Ω _ P _ W hW Z hZ s₁ y₁ t₁ x₁ s₂ y₂ t₂ x₂ h₁ h₂
  -- Convert the chaos moment to an actual-field second moment at any endpoints.
  have hsecond (s y t x : ℝ) (h : s < t) :
      Integrable (fun ω => Z ω (⟨(s, y, t, x), h.le⟩, 1) ^ 2) P ∧
      (∫ ω, Z ω (⟨(s, y, t, x), h.le⟩, 1) ^ 2 ∂P) ≤
        A * Real.exp (A * (t - s)) := by
    have hdata := hZ
    obtain ⟨_, I, hI, hpoint⟩ := hdata
    obtain ⟨V, hV, hZV⟩ := (hpoint s y t x 1 h.le).1 h
    have hb := hmoment Ω P W hW I hI s y t x 1 V h.le hV
    simp only [one_pow, mul_one] at hb
    have hpos := (GreensCDRP.isRnField_ae_positive Ω P W hW Z hZ).mono
      (fun _ hp => hp s y t x 1 h.le)
    have hpw : (∫⁻ ω, ENNReal.ofReal
        (Z ω (⟨(s, y, t, x), h.le⟩, 1) ^ (2 : ℝ)) ∂P) ≤
        ENNReal.ofReal (A * Real.exp (A * (t - s))) := by
      convert hb using 1
      apply lintegral_congr_ae
      filter_upwards [hZV, hpos] with ω he hp
      rw [he] at hp ⊢
      rw [abs_of_pos hp, ENNReal.ofReal_rpow_of_pos hp]
    have hm : Measurable (fun ω => Z ω (⟨(s, y, t, x), h.le⟩, 1) ^ (2 : ℝ)) :=
      ((ContinuousMap.measurable_eval _).comp hZ.1).pow_const (2 : ℝ)
    have hn : ∀ᵐ ω ∂P, 0 ≤ Z ω (⟨(s, y, t, x), h.le⟩, 1) ^ (2 : ℝ) :=
      hpos.mono fun _ hp => Real.rpow_nonneg hp.le _
    have hi : Integrable (fun ω => Z ω (⟨(s, y, t, x), h.le⟩, 1) ^ (2 : ℝ)) P :=
      ⟨hm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hn).mpr
        (hpw.trans_lt ENNReal.ofReal_lt_top)⟩
    rw [← ofReal_integral_eq_lintegral_ofReal hi hn] at hpw
    have hr := (ENNReal.ofReal_le_ofReal_iff (mul_pos hA (Real.exp_pos _)).le).mp hpw
    simpa only [Real.rpow_two] using And.intro hi hr
  have hsq₁ := hsecond s₁ y₁ t₁ x₁ h₁
  have hsq₂ := hsecond s₂ y₂ t₂ x₂ h₂
  have hm₁ : Measurable (fun ω => Z ω (⟨(s₁, y₁, t₁, x₁), h₁.le⟩, 1)) :=
    (ContinuousMap.measurable_eval _).comp hZ.1
  have hm₂ : Measurable (fun ω => Z ω (⟨(s₂, y₂, t₂, x₂), h₂.le⟩, 1)) :=
    (ContinuousMap.measurable_eval _).comp hZ.1
  -- Control the product on the same probability space by the two squares.
  have hl₁ := (memLp_two_iff_integrable_sq hm₁.aestronglyMeasurable).mpr hsq₁.1
  have hl₂ := (memLp_two_iff_integrable_sq hm₂.aestronglyMeasurable).mpr hsq₂.1
  have hi := hl₁.integrable_mul hl₂
  refine ⟨hi, ?_⟩
  have hbound := integral_mono hi ((hsq₁.1.add hsq₂.1).div_const 2)
    (fun ω => by
      dsimp
      have hs := sq_nonneg
        (Z ω (⟨(s₁, y₁, t₁, x₁), h₁.le⟩, 1) -
         Z ω (⟨(s₂, y₂, t₂, x₂), h₂.le⟩, 1))
      nlinarith)
  rw [integral_div] at hbound
  simp only [Pi.add_apply, Pi.mul_apply] at hbound
  rw [integral_add hsq₁.1 hsq₂.1] at hbound
  -- Both durations are positive, so one exponential dominates each envelope.
  have hd₁ : 0 ≤ t₁ - s₁ := sub_nonneg.mpr h₁.le
  have hd₂ : 0 ≤ t₂ - s₂ := sub_nonneg.mpr h₂.le
  have he₁ : A * Real.exp (A * (t₁ - s₁)) ≤
      C * Real.exp (C * ((t₁ - s₁) + (t₂ - s₂))) := by
    gcongr
    nlinarith
  have he₂ : A * Real.exp (A * (t₂ - s₂)) ≤
      C * Real.exp (C * ((t₁ - s₁) + (t₂ - s₂))) := by
    gcongr
    nlinarith
  linarith [hsq₁.2, hsq₂.2]

end KPZErgodicity

end
