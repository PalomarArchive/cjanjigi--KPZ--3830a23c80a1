module

public import KPZErgodicity.Main.Shape.GreenBoundedGap

/-! # Translated Green box moments

The common box estimate for the short connectors in `aux0001` and KE38,
using the shift and slab moment estimate of `Z-cont1`.
-/

@[expose] public section

namespace KPZErgodicity

open MeasureTheory ProbabilityTheory
open scoped ENNReal

/-- The box readout has a translation-invariant law, as in `Z-cont1`. -/
theorem greenBoxPowerSup_spaceTimeShift_identDistrib
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z) (a T K u z : ℝ) :
    IdentDistrib (fun ω => greenBoxPowerSup a T K ((Z ω).comp (greenSpaceTimeShift u z)))
      (fun ω => greenBoxPowerSup a T K (Z ω)) P P :=
  (normalizedGreenField_spaceTimeShift_identDistrib P W hW Z hZ u z).comp
    (measurable_greenBoxPowerSup a T K)

/-- The positive-part normalized Green box supremum has a uniform first moment
for `aux0001` and KE38, using `greenBoxPowerSup_slab_moments_le_width` (`Z-cont1`). -/
theorem greenBoxPowerSup_spaceTimeShift_first_moment_le
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z) :
    ∃ k : ℕ, 0 < k ∧ ∃ A : ℝ≥0∞, A < ∞ ∧ ∀ K : ℝ, 1 < K → ∀ u z : ℝ,
      (∫⁻ ω, greenBoxPowerSup 1 2 K ((Z ω).comp (greenSpaceTimeShift u z)) ∂P) ≤
        1 + A * ENNReal.ofReal (K ^ (3 * k)) := by
  obtain ⟨k, hk, A, hA, hmom⟩ :=
    greenBoxPowerSup_slab_moments_le_width P W hW Z hZ 2 (by norm_num)
  refine ⟨k, hk, A, hA, fun K hK u z => ?_⟩
  -- Transfer both readouts to the unshifted field.
  rw [(greenBoxPowerSup_spaceTimeShift_identDistrib P W hW Z hZ 1 2 K u z).lintegral_eq]
  have hhigh : (∫⁻ ω, greenBoxPowerSup (k : ℝ) 2 K (Z ω) ∂P) ≤
      A * ENNReal.ofReal (K ^ (3 * k)) := by
    rw [← (greenBoxPowerSup_timeShift_identDistrib P W hW Z hZ k 2 K 0).lintegral_eq]
    exact (hmom K hK 0).1
  -- Pointwise, a nonnegative value is bounded by one plus its kth power.
  have hpoint (ω : Ω) : greenBoxPowerSup 1 2 K (Z ω) ≤
      1 + greenBoxPowerSup (k : ℝ) 2 K (Z ω) := by
    apply iSup_le
    intro q
    simp only [ENNReal.rpow_one]
    let v := ENNReal.ofReal (Z ω (⟨q.1, q.2.1⟩, 1))
    have hv : v ≤ 1 + v ^ k := by
      by_cases h : v ≤ 1
      · exact h.trans le_self_add
      · have hpow : v ≤ v ^ k := by
          simpa only [pow_one] using
            (pow_le_pow_right' (le_of_not_ge h) (show 1 ≤ k from hk))
        exact hpow.trans le_add_self
    have hs : v ^ k ≤ greenBoxPowerSup (k : ℝ) 2 K (Z ω) := by
      change v ^ k ≤ ⨆ q : ↥(GreensCDRP.timeSpaceBox 2 K),
        ENNReal.ofReal (Z ω (⟨q.1, q.2.1⟩, 1)) ^ (k : ℝ)
      simpa only [ENNReal.rpow_natCast] using
        (le_iSup (fun q : ↥(GreensCDRP.timeSpaceBox 2 K) =>
          ENNReal.ofReal (Z ω (⟨q.1, q.2.1⟩, 1)) ^ (k : ℝ)) q)
    exact hv.trans (add_le_add_right hs 1)
  -- Integrate the pointwise bound and apply the slab estimate.
  calc
    _ ≤ ∫⁻ ω, 1 + greenBoxPowerSup (k : ℝ) 2 K (Z ω) ∂P := lintegral_mono hpoint
    _ = 1 + ∫⁻ ω, greenBoxPowerSup (k : ℝ) 2 K (Z ω) ∂P := by
      rw [lintegral_add_left measurable_const]
      simp only [lintegral_one, measure_univ]
    _ ≤ _ := add_le_add_right hhigh 1

end KPZErgodicity
