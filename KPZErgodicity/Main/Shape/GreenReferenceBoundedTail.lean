module

public import KPZErgodicity.Main.Shape.GreenGridCellLaws
public import KPZErgodicity.Main.Shape.GreenBoundedGap

@[expose] public section

namespace KPZErgodicity

open MeasureTheory ProbabilityTheory
open scoped ENNReal

/-- The slab tail `greenBoxPowerSup_slab_tail_le_width` controls the reference
oscillation in `lm:Z-grid` uniformly over any bounded range of durations. -/
theorem green_reference_bounded_duration_tail
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z) (H : ℝ) (hH : 1 ≤ H) :
    ∃ A b : ℝ, 0 < A ∧ 0 < b ∧ ∀ d : Set.Ioi (0 : ℝ),
      1 ≤ (d : ℝ) → (d : ℝ) ≤ H → ∀ r : ℝ, 0 ≤ r →
      P {ω | ∃ hz : green_positive (Z ω),
        r < greenGridSpatialOscillation ⟨Z ω, hz⟩ d} ≤
        ENNReal.ofReal (A * Real.exp (-b * r)) := by
  classical
  let T : ℝ := H + 2
  have hT : 1 < T := by dsimp [T]; linarith
  obtain ⟨k, hk, C, hC, htail⟩ :=
    greenBoxPowerSup_slab_tail_le_width P W hW Z hZ T hT
  let D : ℝ≥0∞ := C * ENNReal.ofReal ((2 : ℝ) ^ (3 * k))
  have hD : D < ∞ := by
    exact ENNReal.mul_lt_top hC ENNReal.ofReal_lt_top
  refine ⟨D.toReal + 1, (k : ℝ) / 2, by positivity, by positivity, ?_⟩
  intro d hd hdH r hr
  let x : ℝ := (k : ℝ) * r / 2
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have hsub : {ω | ∃ hz : green_positive (Z ω),
      r < greenGridSpatialOscillation ⟨Z ω, hz⟩ d} ⊆
      ({ω | ENNReal.ofReal (Real.exp x) ≤
        greenBoxPowerSup (k : ℝ) T 2 ((Z ω).comp (greenTimeShift 0))} ∪
       {ω | ENNReal.ofReal (Real.exp x) ≤
        greenBoxPowerSup (-(k : ℝ)) T 2 ((Z ω).comp (greenTimeShift 0))}) := by
    intro ω hω
    obtain ⟨hz, hosc⟩ := hω
    by_contra hn
    have hp : greenBoxPowerSup (k : ℝ) T 2 ((Z ω).comp (greenTimeShift 0)) <
        ENNReal.ofReal (Real.exp x) := lt_of_not_ge (fun h => hn (Or.inl h))
    have hm : greenBoxPowerSup (-(k : ℝ)) T 2 ((Z ω).comp (greenTimeShift 0)) <
        ENNReal.ofReal (Real.exp x) := lt_of_not_ge (fun h => hn (Or.inr h))
    -- Both powers bound each normalized log on the closed unit cell.
    have hlog (w : ℝ) (hw : w ∈ Set.Icc (0 : ℝ) 1) :
        |Real.log (greenGridReferenceSlice (Z ω) d 0 w)| ≤ r / 2 := by
      have hmem : (0, 0, (d : ℝ), w) ∈ GreensCDRP.timeSpaceBox T 2 := by
        refine ⟨d.2.le, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨by norm_num, by norm_num⟩,
          ⟨?_, ?_⟩⟩ <;> dsimp [T] <;> linarith [hw.1, hw.2]
      let q : ↥(GreensCDRP.timeSpaceBox T 2) := ⟨_, hmem⟩
      have hz' : 0 < Z ω (⟨(0, 0, (d : ℝ), w), d.2.le⟩, 1) := hz _
      have hpow (a : ℝ) : ENNReal.ofReal
          (Z ω (⟨(0, 0, (d : ℝ), w), d.2.le⟩, 1)) ^ a ≤
          greenBoxPowerSup a T 2 ((Z ω).comp (greenTimeShift 0)) := by
        have he := le_iSup (fun q : ↥(GreensCDRP.timeSpaceBox T 2) =>
          ENNReal.ofReal (((Z ω).comp (greenTimeShift 0)) (⟨q.1, q.2.1⟩, 1)) ^ a) q
        simpa only [greenBoxPowerSup, q, ContinuousMap.comp_apply, greenTimeShift, ContinuousMap.coe_mk,
          add_zero] using he
      have hlogs (a : ℝ) (ha : ENNReal.ofReal
          (Z ω (⟨(0, 0, (d : ℝ), w), d.2.le⟩, 1)) ^ a <
          ENNReal.ofReal (Real.exp x)) :
          Real.log (Z ω (⟨(0, 0, (d : ℝ), w), d.2.le⟩, 1)) * a < x := by
        rw [ENNReal.ofReal_rpow_of_pos hz', Real.rpow_def_of_pos hz',
          ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _), Real.exp_lt_exp] at ha
        exact ha
      have h₁ := hlogs k ((hpow k).trans_lt hp)
      have h₂ := hlogs (-(k : ℝ)) ((hpow (-(k : ℝ))).trans_lt hm)
      simp only [greenGridReferenceSlice, ContinuousMap.coe_mk, zero_add]
      apply abs_le.mpr
      constructor <;> dsimp [x] at * <;> nlinarith
    -- Cancel the parabola and apply the triangle inequality at both endpoints.
    rw [greenGridSpatialOscillation_eq_normalized_log] at hosc
    have hbound : sSup ((fun w => |Real.log (greenGridReferenceSlice (Z ω) d 0 w) -
        Real.log (greenGridReferenceSlice (Z ω) d 0 0)|) '' Set.Icc (0 : ℝ) 1) ≤ r := by
      apply csSup_le
      · exact ⟨_, ⟨0, by norm_num, rfl⟩⟩
      · rintro _ ⟨w, hw, rfl⟩
        have htri := abs_sub (Real.log (greenGridReferenceSlice (Z ω) d 0 w))
          (Real.log (greenGridReferenceSlice (Z ω) d 0 0))
        have h₀ := hlog 0 (by norm_num)
        have hw' := hlog w hw
        linarith
    exact (not_lt_of_ge hbound) hosc
  -- Convert the finite extended-real prefactor to a strictly positive real one.
  calc
    _ ≤ _ := measure_mono hsub
    _ ≤ D * ENNReal.ofReal (Real.exp (-x)) := htail 2 (by norm_num) 0 x
    _ ≤ ENNReal.ofReal ((D.toReal + 1) * Real.exp (-((k : ℝ) / 2) * r)) := by
      have hD' : D ≤ ENNReal.ofReal (D.toReal + 1) := by
        calc
          D = ENNReal.ofReal D.toReal := (ENNReal.ofReal_toReal hD.ne).symm
          _ ≤ ENNReal.ofReal (D.toReal + 1) := ENNReal.ofReal_le_ofReal (by linarith)
      have he : -x = -((k : ℝ) / 2) * r := by dsimp [x]; ring
      rw [he, ENNReal.ofReal_mul (by positivity)]
      exact mul_le_mul_left hD' _

end KPZErgodicity
