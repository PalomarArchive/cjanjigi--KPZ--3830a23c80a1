module

public import KPZErgodicity.Frozen.Main.GreenGridLocalInput.GreenGridSpatialOscillation
public import KPZErgodicity.Main.Shape.CghSpatialShift

@[expose] public section

namespace KPZErgodicity
open scoped NNReal

/-- The scale used by `greenGridSpatialOscillation` and `cghLocalOscillation` in
run `KM-PROVE-GRID-OSCILLATION`. -/
noncomputable def cghGridEpsilon (d : Set.Ioi (0 : ℝ)) (hd : 1 ≤ (d : ℝ)) :
    Set.Ioc (0 : ℝ) 1 :=
  ⟨(d : ℝ) ^ (-(2 / 3 : ℝ)), Real.rpow_pos_of_pos d.2 _,
    Real.rpow_le_one_of_one_le_of_nonpos hd (by norm_num)⟩

/-- The square-root scale in `cghLocalFluctuationEvent`, as required by run
`KM-PROVE-GRID-OSCILLATION`. -/
theorem sqrt_cghGridEpsilon (d : Set.Ioi (0 : ℝ)) (hd : 1 ≤ (d : ℝ)) :
    Real.sqrt (cghGridEpsilon d hd : ℝ) = (d : ℝ) ^ (-(1 / 3 : ℝ)) := by
  change Real.sqrt ((d : ℝ) ^ (-(2 / 3 : ℝ))) = _
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul d.2.le]
  congr 1; norm_num

/-- The spatial interval scale in `cghLocalOscillation` maps its endpoint to one;
see run `KM-PROVE-GRID-OSCILLATION`. -/
theorem cghGridEpsilon_mul_scale (d : Set.Ioi (0 : ℝ)) (hd : 1 ≤ (d : ℝ)) :
    (d : ℝ) ^ (2 / 3 : ℝ) * (cghGridEpsilon d hd : ℝ) = 1 := by
  change (d : ℝ) ^ (2 / 3 : ℝ) * (d : ℝ) ^ (-(2 / 3 : ℝ)) = 1
  rw [← Real.rpow_add d.2]
  norm_num

/-- The increment of `cghParabolicHeight` agrees with the corrected
`narrowWedgeHeight` increment; see `cghParabolicHeight_eq_normalized_log`
and run `KM-PROVE-GRID-OSCILLATION`. -/
theorem cghParabolicHeight_increment_grid (z : PositiveGreenFunction)
    (d : Set.Ioi (0 : ℝ)) (v : ℝ) :
    cghParabolicHeight z d v - cghParabolicHeight z d 0 =
      (d : ℝ) ^ (-(1 / 3 : ℝ)) *
        (narrowWedgeHeight z d ((d : ℝ) ^ (2 / 3 : ℝ) * v) -
          narrowWedgeHeight z d 0 + ((d : ℝ) ^ (2 / 3 : ℝ) * v) ^ 2 /
            (2 * (d : ℝ))) := by
  have hs : Real.sqrt (2 * Real.pi * (d : ℝ)) ≠ 0 :=
    (Real.sqrt_pos.mpr (mul_pos (mul_pos two_pos Real.pi_pos) d.2)).ne'
  have hh (w : ℝ) : narrowWedgeHeight z d w =
      -Real.log (2 * Real.pi * (d : ℝ)) / 2 - w ^ 2 / (2 * (d : ℝ)) +
        Real.log (z.1 (⟨(0, 0, (d : ℝ), w), d.2.le⟩, 1)) := by
    have hz := z.2 ⟨(0, 0, (d : ℝ), w), d.2.le⟩
    change Real.log (GreensCDRP.heat ((d : ℝ) - 0) (w - 0) *
      z.1 (⟨(0, 0, (d : ℝ), w), d.2.le⟩, 1)) = _
    simp only [sub_zero]
    rw [GreensCDRP.heat, Set.indicator_of_mem d.2, mul_one,
      Real.log_mul (mul_ne_zero (inv_ne_zero hs) (Real.exp_ne_zero _)) hz.ne',
      Real.log_mul (inv_ne_zero hs) (Real.exp_ne_zero _), Real.log_inv,
      Real.log_sqrt (mul_pos (mul_pos two_pos Real.pi_pos) d.2).le, Real.log_exp]
    ring
  rw [cghParabolicHeight_eq_normalized_log, cghParabolicHeight_eq_normalized_log,
    hh, hh]
  simp only [mul_zero]
  ring

/-- The compact oscillations in `greenGridSpatialOscillation` and
`cghLocalOscillation` agree under the spatial scaling of run
`KM-PROVE-GRID-OSCILLATION`. -/
theorem greenGridSpatialOscillation_eq_cghLocalOscillation
    (z : PositiveGreenFunction) (d : Set.Ioi (0 : ℝ)) (hd : 1 ≤ (d : ℝ)) :
    greenGridSpatialOscillation z d = (d : ℝ) ^ (1 / 3 : ℝ) *
      cghLocalOscillation z d (cghGridEpsilon d hd) 0 := by
  let a : ℝ := (d : ℝ) ^ (2 / 3 : ℝ)
  let b : ℝ := (d : ℝ) ^ (1 / 3 : ℝ)
  let c : ℝ := (d : ℝ) ^ (-(1 / 3 : ℝ))
  let ε : ℝ := cghGridEpsilon d hd
  let f : ℝ → ℝ := fun w => |narrowWedgeHeight z d w - narrowWedgeHeight z d 0 +
    w ^ 2 / (2 * (d : ℝ))|
  let g : ℝ → ℝ := fun v => |cghParabolicHeight z d v - cghParabolicHeight z d 0|
  have ha : 0 < a := Real.rpow_pos_of_pos d.2 _
  have hb : 0 < b := Real.rpow_pos_of_pos d.2 _
  have hc : 0 < c := Real.rpow_pos_of_pos d.2 _
  have hbc : b * c = 1 := by
    dsimp [b, c]
    rw [← Real.rpow_add d.2]
    norm_num
  have haε : a * ε = 1 := cghGridEpsilon_mul_scale d hd
  have hε : 0 < ε := (cghGridEpsilon d hd).2.1
  -- The pointwise increment is multiplied by the inverse height scale.
  have hpoint (v : ℝ) : f (a * v) = b * g v := by
    dsimp [f, g]
    rw [cghParabolicHeight_increment_grid, abs_mul, abs_of_pos hc]
    change _ = b * (c * _)
    rw [← mul_assoc, hbc, one_mul]
  -- Positive multiplication sends the whole local interval onto the grid interval.
  have himage : f '' Set.Icc (0 : ℝ) 1 =
      (fun x => b * x) '' (g '' Set.Icc 0 ε) := by
    ext x
    constructor
    · rintro ⟨w, hw, rfl⟩
      have hv : w / a ∈ Set.Icc 0 ε := by
        constructor
        · exact div_nonneg hw.1 ha.le
        · apply (div_le_iff₀ ha).2
          nlinarith [hw.2, haε]
      refine ⟨g (w / a), ⟨w / a, hv, rfl⟩, ?_⟩
      change b * g (w / a) = f w
      rw [← hpoint, mul_div_cancel₀ w ha.ne']
    · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      refine ⟨a * v, ⟨mul_nonneg ha.le hv.1, ?_⟩, hpoint v⟩
      nlinarith [mul_le_mul_of_nonneg_left hv.2 ha.le, haε]
  -- Continuity supplies bounded, nonempty image sets for conditional suprema.
  have hgcont : Continuous g := by
    have hp : Continuous (fun v : ℝ => cghParabolicHeight z d v) := by
      simpa only [cghParabolicProfile, ContinuousMap.coe_mk, zero_add] using
        (cghParabolicProfile z d 0).continuous
    exact (hp.sub continuous_const).abs
  have hcompact : IsCompact (g '' Set.Icc 0 ε) := isCompact_Icc.image hgcont
  have hbounded : BddAbove (g '' Set.Icc 0 ε) := hcompact.bddAbove
  have hnonempty : (g '' Set.Icc 0 ε).Nonempty :=
    ⟨g 0, ⟨0, ⟨le_rfl, hε.le⟩, rfl⟩⟩
  have hbounded' : BddAbove ((fun x => b * x) '' (g '' Set.Icc 0 ε)) :=
    (hcompact.image (continuous_const.mul continuous_id)).bddAbove
  have hnonempty' : ((fun x => b * x) '' (g '' Set.Icc 0 ε)).Nonempty :=
    hnonempty.image _
  simp only [greenGridSpatialOscillation, cghLocalOscillation, zero_add]
  change sSup (f '' Set.Icc 0 1) = b * sSup (g '' Set.Icc 0 ε)
  rw [himage]
  apply le_antisymm
  · apply csSup_le hnonempty'
    rintro _ ⟨x, hx, rfl⟩
    exact mul_le_mul_of_nonneg_left (le_csSup hbounded hx) hb.le
  · rw [mul_comm]
    apply (le_div_iff₀ hb).mp
    -- Compare each local value against the supremum of its scaled image.
    apply csSup_le hnonempty
    intro x hx
    exact (le_div_iff₀ hb).2 (le_csSup hbounded' ⟨x, hx, mul_comm b x⟩)

/-- The threshold event for `greenGridSpatialOscillation` splits into the
`cghLocalFluctuationEvent` and failure of `cghGoodEvent`, as in run
`KM-PROVE-GRID-OSCILLATION`. -/
theorem greenGridSpatialOscillation_event_subset
    {Ω : Type*} (Z : GreensCDRP.NormalizedGreenField Ω)
    (d : Set.Ioi (0 : ℝ)) (hd : 1 ≤ (d : ℝ)) (u : ℝ≥0) :
    {ω | ∃ hz : green_positive (Z ω), (u : ℝ) ≤
      greenGridSpatialOscillation ⟨Z ω, hz⟩ d} ⊆
    cghLocalFluctuationEvent Z d (cghGridEpsilon d hd) u 0 ∪
      {ω | ∃ hz : green_positive (Z ω),
        ⟨Z ω, hz⟩ ∉ cghGoodEvent d (cghGridEpsilon d hd) u 0} := by
  classical
  intro ω hω
  obtain ⟨hz, hosc⟩ := hω
  by_cases hgood : (⟨Z ω, hz⟩ : PositiveGreenFunction) ∈
      cghGoodEvent d (cghGridEpsilon d hd) u 0
  · left
    refine ⟨hz, ?_, hgood⟩
    rw [sqrt_cghGridEpsilon]
    rw [greenGridSpatialOscillation_eq_cghLocalOscillation _ d hd] at hosc
    have hc : 0 ≤ (d : ℝ) ^ (-(1 / 3 : ℝ)) :=
      (Real.rpow_pos_of_pos d.2 _).le
    have hscale : (d : ℝ) ^ (-(1 / 3 : ℝ)) * (d : ℝ) ^ (1 / 3 : ℝ) = 1 := by
      rw [← Real.rpow_add d.2]
      norm_num
    have h := mul_le_mul_of_nonneg_left hosc hc
    rw [← mul_assoc, hscale, one_mul] at h
    simpa only [mul_comm] using h
  · right
    exact ⟨hz, hgood⟩

end KPZErgodicity

end
