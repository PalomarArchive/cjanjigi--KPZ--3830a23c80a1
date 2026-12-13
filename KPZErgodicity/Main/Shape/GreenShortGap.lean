module

public import KPZErgodicity.Main.Shape.GreenBoundedGap
import Mathlib.Tactic

@[expose] public section

namespace KPZErgodicity

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

/-- Positive and reciprocal point moments control both fixed-horizon `D`
factors required by the slab estimate in `Z-cont1`. -/
theorem green_point_moment_envelopes_bounded
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z) (q : ℝ) (hq : 0 < q) :
    ∃ M : ℝ≥0∞, M < ∞ ∧
      (⨆ (r : ℝ) (hr : r ∈ Set.Icc 0 4),
        ∫⁻ ω, GreensCDRP.momentWeight q (Z ω (⟨(0, 0, r, 0), hr.1⟩, 1)) ∂P) ≤ M ∧
      (⨆ (r : ℝ) (hr : r ∈ Set.Icc 0 4),
        ∫⁻ ω, GreensCDRP.momentWeight (-q) (Z ω (⟨(0, 0, r, 0), hr.1⟩, 1)) ∂P) ≤ M := by
  simpa only [show (2 : ℝ) * 2 = 4 by norm_num] using
    green_point_moment_envelopes_bounded_width P W hW Z hZ 2 q (by norm_num) hq

/-- A fixed integer moment gives polynomial spatial-radius bounds for both
slab suprema in `Z-cont1`, uniformly over every time translate. -/
theorem greenBoxPowerSup_slab_moments_le
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z) :
    ∃ k : ℕ, 0 < k ∧ ∃ A : ℝ≥0∞, A < ∞ ∧ ∀ K : ℝ, 1 < K → ∀ u : ℝ,
      (∫⁻ ω, greenBoxPowerSup (k : ℝ) 2 K ((Z ω).comp (greenTimeShift u)) ∂P) ≤
        A * ENNReal.ofReal (K ^ (3 * k)) ∧
      (∫⁻ ω, greenBoxPowerSup (-(k : ℝ)) 2 K ((Z ω).comp (greenTimeShift u)) ∂P) ≤
        A * ENNReal.ofReal (K ^ (3 * k)) := by
  exact greenBoxPowerSup_slab_moments_le_width P W hW Z hZ 2 (by norm_num)

/-- Markov's inequality gives an exponential threshold factor for the two
slab tails in `Z-cont1`, uniformly over the slab location. -/
theorem greenBoxPowerSup_slab_tail_le
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z) :
    ∃ k : ℕ, 0 < k ∧ ∃ A : ℝ≥0∞, A < ∞ ∧ ∀ K : ℝ, 1 < K → ∀ u r : ℝ,
      P ({ω | ENNReal.ofReal (Real.exp r) ≤
          greenBoxPowerSup (k : ℝ) 2 K ((Z ω).comp (greenTimeShift u))} ∪
        {ω | ENNReal.ofReal (Real.exp r) ≤
          greenBoxPowerSup (-(k : ℝ)) 2 K ((Z ω).comp (greenTimeShift u))}) ≤
        A * ENNReal.ofReal (K ^ (3 * k)) * ENNReal.ofReal (Real.exp (-r)) := by
  exact greenBoxPowerSup_slab_tail_le_width P W hW Z hZ 2 (by norm_num)

/-- The integer-slab union has summable exponential tails, so both powers are
eventually small on all slabs meeting an expanding box (`Z-cont1`). -/
theorem greenBoxPowerSup_slabs_eventually_lt
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z) :
    ∃ k : ℕ, 0 < k ∧ ∀ (R : ℕ) (δ : ℝ), 0 < δ → ∀ᵐ ω ∂P,
      ∀ᶠ n : ℕ in atTop, ∀ m : ℤ,
        m ∈ Finset.Icc (-(((R + 2) * (n + 1) : ℕ) : ℤ)) ((R + 2) * (n + 1)) →
        greenBoxPowerSup (k : ℝ) 2 ((R + 2 : ℕ) * (n + 1 : ℕ))
          ((Z ω).comp (greenTimeShift m)) < ENNReal.ofReal (Real.exp (δ * (n + 1))) ∧
        greenBoxPowerSup (-(k : ℝ)) 2 ((R + 2 : ℕ) * (n + 1 : ℕ))
          ((Z ω).comp (greenTimeShift m)) < ENNReal.ofReal (Real.exp (δ * (n + 1))) := by
  simpa only [Nat.cast_ofNat] using
    greenBoxPowerSup_slabs_eventually_lt_width P W hW Z hZ 2 (by norm_num)

/-- On one probability-one event, the uncentered logarithm is uniformly
sublinear on the exact expanding-box carrier at durations at most one
(`Z-cont1`), including the normalized diagonal. -/
theorem green_short_gap_log_eventually_lt
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z) :
    ∀ᵐ ω ∂P, ∃ _hz : green_positive (Z ω), ∀ C : ℝ, 0 < C → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n : ℕ+ in atTop, ∀ p : ↥(greenExpandingBox C n),
        p.1.1.2.2.1 - p.1.1.1 ≤ 1 →
          |Real.log (Z ω (p.1, 1))| < ε * (n : ℝ) := by
  filter_upwards [green_bounded_gap_log_eventually_lt P W hW Z hZ] with ω hω
  obtain ⟨hz, h⟩ := hω
  exact ⟨hz, fun C hC ε hε => h C hC 1 (by norm_num) ε hε⟩

/-- The short-duration version of the expanding-box error convention in
`Z-cont1`, with an arbitrary drift parameter. -/
noncomputable def greenShortGapError (z : PositiveGreenFunction) (a C : ℝ) (n : ℕ+) : ℝ≥0∞ :=
  ENNReal.ofReal ((n : ℝ)⁻¹) *
    ⨆ p : ↥(greenExpandingBox C n), ⨆ (_ : p.1.1.2.2.1 - p.1.1.1 ≤ 1),
      ENNReal.ofReal |Real.log (z.1 (p.1, 1)) - a * (p.1.1.2.2.1 - p.1.1.1)|

/-- The uncentered logarithmic expanding-box error tends to zero on one event
for every positive box size (`Z-cont1`). -/
theorem green_short_gap_shape_uncentered
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z) :
    ∀ᵐ ω ∂P, ∃ hz : green_positive (Z ω), ∀ C : ℝ, 0 < C →
      Tendsto (greenShortGapError ⟨Z ω, hz⟩ 0 C) atTop (𝓝 0) := by
  filter_upwards [green_short_gap_log_eventually_lt P W hW Z hZ] with ω hω
  obtain ⟨hz, hlog⟩ := hω
  refine ⟨hz, fun C hC => ENNReal.tendsto_nhds_zero.2 fun η hη => ?_⟩
  obtain ⟨ε, _, hε, hεη⟩ := ENNReal.lt_iff_exists_real_btwn.1 hη
  have hεpos : 0 < ε := ENNReal.ofReal_pos.1 hε
  filter_upwards [hlog C hC ε hεpos] with n hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast n.pos
  have hs : (⨆ p : ↥(greenExpandingBox C n), ⨆ (_ : p.1.1.2.2.1 - p.1.1.1 ≤ 1),
      ENNReal.ofReal |Real.log (Z ω (p.1, 1))|) ≤ ENNReal.ofReal (ε * (n : ℝ)) :=
    iSup_le fun p => iSup_le fun hgap => ENNReal.ofReal_le_ofReal (hn p hgap).le
  calc
    greenShortGapError ⟨Z ω, hz⟩ 0 C n
        ≤ ENNReal.ofReal ((n : ℝ)⁻¹) * ENNReal.ofReal (ε * (n : ℝ)) := by
          simp only [greenShortGapError, zero_mul, sub_zero]
          exact mul_le_mul_right hs _
    _ = ENNReal.ofReal ε := by
      rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hnpos.le)]
      congr 1
      field_simp
    _ ≤ η := hεη.le

/-- The bounded-duration Green shape estimate (`Z-cont1`) holds on a single
probability-one event for every box size and every fixed drift. -/
theorem green_short_gap_shape
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z) :
    ∀ᵐ ω ∂P, ∃ hz : green_positive (Z ω), ∀ C : ℝ, 0 < C → ∀ a : ℝ,
      Tendsto (greenShortGapError ⟨Z ω, hz⟩ a C) atTop (𝓝 0) := by
  filter_upwards [green_short_gap_log_eventually_lt P W hW Z hZ] with ω hω
  obtain ⟨hz, hlog⟩ := hω
  refine ⟨hz, fun C hC a => ENNReal.tendsto_nhds_zero.2 fun η hη => ?_⟩
  obtain ⟨ε, _, hε, hεη⟩ := ENNReal.lt_iff_exists_real_btwn.1 hη
  have hεpos : 0 < ε := ENNReal.ofReal_pos.1 hε
  have hlarge : ∀ᶠ n : ℕ+ in atTop, |a| ≤ ε / 2 * (n : ℝ) := by
    have ht : Tendsto (fun n : ℕ+ => (n : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp tendsto_PNat_val_atTop_atTop
    filter_upwards [ht.eventually (eventually_ge_atTop (2 * |a| / ε))] with n hn
    have hh := (div_le_iff₀ hεpos).1 hn
    linarith only [hh]
  -- The bounded drift costs at most `|a| / n`.
  filter_upwards [hlog C hC (ε / 2) (by positivity), hlarge] with n hn ha
  have hnpos : (0 : ℝ) < n := by exact_mod_cast n.pos
  have hs : (⨆ p : ↥(greenExpandingBox C n), ⨆ (_ : p.1.1.2.2.1 - p.1.1.1 ≤ 1),
      ENNReal.ofReal |Real.log (Z ω (p.1, 1)) - a * (p.1.1.2.2.1 - p.1.1.1)|) ≤
      ENNReal.ofReal (ε * (n : ℝ)) := by
    refine iSup_le fun p => iSup_le fun hgap => ENNReal.ofReal_le_ofReal ?_
    have hd : 0 ≤ p.1.1.2.2.1 - p.1.1.1 := sub_nonneg.mpr p.1.2
    have ha' : |a * (p.1.1.2.2.1 - p.1.1.1)| ≤ |a| := by
      rw [abs_mul, abs_of_nonneg hd]
      exact (mul_le_mul_of_nonneg_left hgap (abs_nonneg a)).trans_eq (mul_one _)
    have htri := abs_sub (Real.log (Z ω (p.1, 1))) (a * (p.1.1.2.2.1 - p.1.1.1))
    have hp := hn p hgap
    linarith only [htri, ha', ha, hp]
  calc
    greenShortGapError ⟨Z ω, hz⟩ a C n
        ≤ ENNReal.ofReal ((n : ℝ)⁻¹) * ENNReal.ofReal (ε * (n : ℝ)) := mul_le_mul_right hs _
    _ = ENNReal.ofReal ε := by
      rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hnpos.le)]
      congr 1
      field_simp
    _ ≤ η := hεη.le

end KPZErgodicity
