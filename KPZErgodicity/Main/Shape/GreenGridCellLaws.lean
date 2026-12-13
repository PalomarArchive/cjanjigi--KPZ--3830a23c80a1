module

public import KPZErgodicity.Main.Shape.CghSpatialShift
public import KPZErgodicity.Frozen.Main.GreenGridLocalInput.GreenGridSpatialOscillation
import GreensCDRP.Chaos.Law.Covariance

/-! Joint spatial shear for normalized Green slices in `lm:Z-grid` (KE37). -/

@[expose] public section

namespace KPZErgodicity

open MeasureTheory ProbabilityTheory

/-- A normalized Green slice with a fixed terminal offset, as in `lm:Z-grid`. -/
noncomputable def greenGridReferenceSlice (z : GreensCDRP.NormalizedGreenFunction)
    (d : Set.Ioi (0 : ℝ)) (a : ℝ) : C(ℝ, ℝ) :=
  ⟨fun u => z (⟨(0, 0, (d : ℝ), a + u), d.2.le⟩, 1),
    z.continuous.comp (by fun_prop)⟩

/-- `cghNormalizedSlice_identDistrib` makes all terminal evaluations of the
reference slice jointly stationary. -/
theorem greenGridReferenceSlice_identDistrib
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (d : Set.Ioi (0 : ℝ)) (a : ℝ) :
    IdentDistrib (fun ω => greenGridReferenceSlice (Z ω) d a)
      (fun ω => greenGridReferenceSlice (Z ω) d 0) P P := by
  -- The positive CGH spatial scale has a well-defined inverse.
  let c : ℝ := (d : ℝ) ^ (2 / 3 : ℝ)
  have hc : 0 < c := Real.rpow_pos_of_pos d.2 _
  let e : C(ℝ, ℝ) := ⟨fun u => u / c, by fun_prop⟩
  -- Precompose both paths with the same inverse scaling.
  have hlaw := (cghNormalizedSlice_identDistrib P W hW Z hZ d (a / c)).comp
    (ContinuousMap.continuous_precomp e).measurable
  have he (b u : ℝ) : c * (b / c + u / c) = b + u := by
    field_simp
  have hpaths (b : ℝ) (ω : Ω) :
      (cghNormalizedSlice (Z ω) d (b / c)).comp e =
        greenGridReferenceSlice (Z ω) d b := by
    ext u
    simp only [ContinuousMap.comp_apply, cghNormalizedSlice, ContinuousMap.coe_mk,
      greenGridReferenceSlice]
    change (Z ω) (⟨(0, 0, (d : ℝ), c * (b / c + u / c)), d.2.le⟩, 1) = _
    rw [he]
  have hzero (ω : Ω) : (cghNormalizedSlice (Z ω) d 0).comp e =
      greenGridReferenceSlice (Z ω) d 0 := by
    simpa only [zero_div] using hpaths 0 ω
  -- The scaled offset and inverse input recover the literal cell paths.
  simpa only [Function.comp_def, hpaths, hzero] using hlaw

/-- The terminal-spatial Green slice for a cell in `lm:Z-grid`. -/
noncomputable def greenGridTerminalSlice (z : GreensCDRP.NormalizedGreenFunction)
    (s x t y : ℝ) (hst : s < t) : C(ℝ, ℝ) :=
  ⟨fun u => z (⟨(s, x, t, y + u), hst.le⟩, 1),
    z.continuous.comp (by fun_prop)⟩

/-- The common shift law `normalized_chaos_shift_joint_identDistrib` takes
all evaluations of a terminal cell slice to the positive-duration reference slice. -/
theorem greenGridTerminalSlice_identDistrib
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (s x t y : ℝ) (hst : s < t) :
    IdentDistrib (fun ω => greenGridTerminalSlice (Z ω) s x t y hst)
      (fun ω => greenGridReferenceSlice (Z ω) ⟨t - s, sub_pos.mpr hst⟩ 0) P P := by
  classical
  let d : Set.Ioi (0 : ℝ) := ⟨t - s, sub_pos.mpr hst⟩
  let a := y - x
  have hm : Measurable (fun ω => greenGridTerminalSlice (Z ω) s x t y hst) :=
    (ContinuousMap.continuous_precomp
      (⟨fun u => ((⟨(s, x, t, y + u), hst.le⟩ :
        ↥GreensCDRP.timeOrderedQuadruples), (1 : ℝ)), by fun_prop⟩ :
        C(ℝ, ↥GreensCDRP.timeOrderedQuadruples × ℝ))).measurable.comp hZ.1
  have hm' : Measurable (fun ω => greenGridReferenceSlice (Z ω) d a) :=
    (ContinuousMap.continuous_precomp
      (⟨fun u => ((⟨(0, 0, (d : ℝ), a + u), d.2.le⟩ :
        ↥GreensCDRP.timeOrderedQuadruples), (1 : ℝ)), by fun_prop⟩ :
        C(ℝ, ↥GreensCDRP.timeOrderedQuadruples × ℝ))).measurable.comp hZ.1
  have hshift : IdentDistrib (fun ω => greenGridTerminalSlice (Z ω) s x t y hst)
      (fun ω => greenGridReferenceSlice (Z ω) d a) P P := by
    apply PathLaws.identDistrib_continuous_of_fin_eval hm.aemeasurable hm'.aemeasurable
    intro n u
    obtain ⟨_, I, hI, hpoint⟩ := hZ
    -- Translate all finite evaluations by the same space-time vector.
    have ht : (d : ℝ) + s = t := by dsimp [d]; ring
    have hy (i : Fin n) : (a + u i) + x = y + u i := by dsimp [a]; ring
    choose V hV hZV using fun i => (hpoint 0 0 d (a + u i) 1 d.2.le).1 d.2
    choose V' hV' hZV' using fun i => (hpoint s x t (y + u i) 1 hst.le).1 hst
    have hV'' (i : Fin n) : GreensCDRP.HasChaosSeriesSum P I 1
        (fun k q => GreensCDRP.rhoK k (0 + s) (0 + x) ((d : ℝ) + s)
          ((a + u i) + x) q / GreensCDRP.heat (((d : ℝ) + s) - (0 + s))
          (((a + u i) + x) - (0 + x))) (V' i) := by
      simpa only [zero_add, ht, hy] using hV' i
    have hlaw := (GreensCDRP.normalized_chaos_shift_joint_identDistrib P W I n
      (fun _ => 0) (fun _ => 0) (fun _ => d) (fun i => a + u i) (fun _ => 1)
      s x V V' hW (fun k _ => hI k) (fun _ => d.2) hV hV'').1
    -- Replace the chaos sums by the actual field evaluations.
    have hl : (fun ω i => greenGridTerminalSlice (Z ω) s x t y hst (u i)) =ᵐ[P]
        (fun ω i => 1 + V' i ω) := by
      filter_upwards [ae_all_iff.mpr hZV'] with ω hω
      exact funext hω
    have hr : (fun ω i => greenGridReferenceSlice (Z ω) d a (u i)) =ᵐ[P]
        (fun ω i => 1 + V i ω) := by
      filter_upwards [ae_all_iff.mpr hZV] with ω hω
      exact funext hω
    have hml : AEMeasurable (fun ω i => greenGridTerminalSlice (Z ω) s x t y hst (u i)) P :=
      (measurable_pi_iff.mpr fun i => (ContinuousMap.measurable_eval (u i)).comp hm).aemeasurable
    have hmr : AEMeasurable (fun ω i => greenGridReferenceSlice (Z ω) d a (u i)) P :=
      (measurable_pi_iff.mpr fun i => (ContinuousMap.measurable_eval (u i)).comp hm').aemeasurable
    exact (IdentDistrib.of_ae_eq hml hl).trans (hlaw.trans (IdentDistrib.of_ae_eq hmr hr).symm)
  -- The common shear removes the remaining terminal offset.
  exact hshift.trans (greenGridReferenceSlice_identDistrib P W hW Z hZ d a)

/-- The source-spatial Green slice for a cell in `lm:Z-grid`. -/
noncomputable def greenGridSourceSlice (z : GreensCDRP.NormalizedGreenFunction)
    (s x t y : ℝ) (hst : s < t) : C(ℝ, ℝ) :=
  ⟨fun u => z (⟨(s, x + u, t, y), hst.le⟩, 1),
    z.continuous.comp (by fun_prop)⟩

/-- Time reflection `normalized_chaos_timeReflection_joint_identDistrib` and
`greenGridTerminalSlice_identDistrib` give the source cell the reference law. -/
theorem greenGridSourceSlice_identDistrib
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (s x t y : ℝ) (hst : s < t) :
    IdentDistrib (fun ω => greenGridSourceSlice (Z ω) s x t y hst)
      (fun ω => greenGridReferenceSlice (Z ω) ⟨t - s, sub_pos.mpr hst⟩ 0) P P := by
  classical
  have hst' : -t < -s := neg_lt_neg hst
  have hm : Measurable (fun ω => greenGridSourceSlice (Z ω) s x t y hst) :=
    (ContinuousMap.continuous_precomp
      (⟨fun u => ((⟨(s, x + u, t, y), hst.le⟩ :
        ↥GreensCDRP.timeOrderedQuadruples), (1 : ℝ)), by fun_prop⟩ :
        C(ℝ, ↥GreensCDRP.timeOrderedQuadruples × ℝ))).measurable.comp hZ.1
  have hm' : Measurable (fun ω => greenGridTerminalSlice (Z ω) (-t) y (-s) x hst') :=
    (ContinuousMap.continuous_precomp
      (⟨fun u => ((⟨(-t, y, -s, x + u), hst'.le⟩ :
        ↥GreensCDRP.timeOrderedQuadruples), (1 : ℝ)), by fun_prop⟩ :
        C(ℝ, ↥GreensCDRP.timeOrderedQuadruples × ℝ))).measurable.comp hZ.1
  have hreflect : IdentDistrib (fun ω => greenGridSourceSlice (Z ω) s x t y hst)
      (fun ω => greenGridTerminalSlice (Z ω) (-t) y (-s) x hst') P P := by
    apply PathLaws.identDistrib_continuous_of_fin_eval hm.aemeasurable hm'.aemeasurable
    intro n u
    obtain ⟨_, I, hI, hpoint⟩ := hZ
    -- Reflect the entire finite family and exchange source and terminal points.
    choose V hV hZV using fun i => (hpoint s (x + u i) t y 1 hst.le).1 hst
    choose V' hV' hZV' using fun i => (hpoint (-t) y (-s) (x + u i) 1 hst'.le).1 hst'
    have hlaw := (GreensCDRP.normalized_chaos_timeReflection_joint_identDistrib P W I n
      (fun _ => s) (fun i => x + u i) (fun _ => t) (fun _ => y) (fun _ => 1)
      V V' hW (fun k _ => hI k) (fun _ => hst) hV hV').1
    -- Transfer both vectors from their chaos sums to actual field evaluations.
    have hl : (fun ω i => greenGridSourceSlice (Z ω) s x t y hst (u i)) =ᵐ[P]
        (fun ω i => 1 + V i ω) := by
      filter_upwards [ae_all_iff.mpr hZV] with ω hω
      exact funext hω
    have hr : (fun ω i => greenGridTerminalSlice (Z ω) (-t) y (-s) x hst' (u i)) =ᵐ[P]
        (fun ω i => 1 + V' i ω) := by
      filter_upwards [ae_all_iff.mpr hZV'] with ω hω
      exact funext hω
    have hml : AEMeasurable (fun ω i => greenGridSourceSlice (Z ω) s x t y hst (u i)) P :=
      (measurable_pi_iff.mpr fun i => (ContinuousMap.measurable_eval (u i)).comp hm).aemeasurable
    have hmr : AEMeasurable
        (fun ω i => greenGridTerminalSlice (Z ω) (-t) y (-s) x hst' (u i)) P :=
      (measurable_pi_iff.mpr fun i => (ContinuousMap.measurable_eval (u i)).comp hm').aemeasurable
    exact (IdentDistrib.of_ae_eq hml hl).trans
      (hlaw.symm.trans (IdentDistrib.of_ae_eq hmr hr).symm)
  -- Reflection preserves the positive duration t - s.
  have hd : -s - -t = t - s := by ring
  simpa only [hd] using hreflect.trans
    (greenGridTerminalSlice_identDistrib P W hW Z hZ (-t) y (-s) x hst')

/-- The heat-kernel parabola cancels in the reference increment of
`greenGridSpatialOscillation`; see `lm:Z-grid` (KE37). -/
theorem greenGridSpatialOscillation_eq_normalized_log (z : PositiveGreenFunction)
    (d : Set.Ioi (0 : ℝ)) :
    greenGridSpatialOscillation z d =
      sSup ((fun w => |Real.log (greenGridReferenceSlice z.1 d 0 w) -
        Real.log (greenGridReferenceSlice z.1 d 0 0)|) '' Set.Icc (0 : ℝ) 1) := by
  have hs : Real.sqrt (2 * Real.pi * (d : ℝ)) ≠ 0 :=
    (Real.sqrt_pos.mpr (mul_pos (mul_pos two_pos Real.pi_pos) d.2)).ne'
  have hh (w : ℝ) : narrowWedgeHeight z d w =
      -Real.log (2 * Real.pi * (d : ℝ)) / 2 - w ^ 2 / (2 * (d : ℝ)) +
        Real.log (z.1 (⟨(0, 0, (d : ℝ), w), d.2.le⟩, 1)) := by
    -- Expand the positive heat kernel and normalized field.
    have hz := z.2 ⟨(0, 0, (d : ℝ), w), d.2.le⟩
    change Real.log (GreensCDRP.heat ((d : ℝ) - 0) (w - 0) *
      z.1 (⟨(0, 0, (d : ℝ), w), d.2.le⟩, 1)) = _
    simp only [sub_zero]
    rw [GreensCDRP.heat, Set.indicator_of_mem d.2, mul_one,
      Real.log_mul (mul_ne_zero (inv_ne_zero hs) (Real.exp_ne_zero _)) hz.ne',
      Real.log_mul (inv_ne_zero hs) (Real.exp_ne_zero _), Real.log_inv,
      Real.log_sqrt (mul_pos (mul_pos two_pos Real.pi_pos) d.2).le, Real.log_exp]
    ring
  -- The spatial heat cost and the displayed quadratic term cancel pointwise.
  unfold greenGridSpatialOscillation
  congr 1
  apply congrArg (fun f : ℝ → ℝ => f '' Set.Icc (0 : ℝ) 1)
  funext w
  rw [hh w, hh 0]
  simp only [greenGridReferenceSlice, ContinuousMap.coe_mk, zero_add]
  congr 1
  ring

private noncomputable def gridDense : Set (Set.Icc (0 : ℝ) 1) :=
  Classical.choose (TopologicalSpace.exists_countable_dense (Set.Icc (0 : ℝ) 1))

private theorem gridDense_countable : gridDense.Countable :=
  (Classical.choose_spec (TopologicalSpace.exists_countable_dense (Set.Icc (0 : ℝ) 1))).1

private theorem gridDense_dense : Dense gridDense :=
  (Classical.choose_spec (TopologicalSpace.exists_countable_dense (Set.Icc (0 : ℝ) 1))).2

private def gridPathEvent (r : ℝ) : Set C(ℝ, ℝ) :=
  {f | ∃ u : gridDense, r < |Real.log (f u.1) - Real.log (f 0)|}

private theorem measurableSet_gridPathEvent (r : ℝ) : MeasurableSet (gridPathEvent r) := by
  let : Countable gridDense := gridDense_countable.to_subtype
  simpa only [gridPathEvent, Set.ofPred_exists, Function.comp_apply, Pi.sub_apply] using (MeasurableSet.iUnion fun u : gridDense =>
    measurableSet_lt (measurable_const : Measurable (fun _ : C(ℝ, ℝ) => r))
      (continuous_abs.measurable.comp ((Real.measurable_log.comp (ContinuousMap.measurable_eval (u.1 : ℝ))).sub
        (Real.measurable_log.comp (ContinuousMap.measurable_eval 0)))))

private theorem gridPathEvent_iff (f : C(ℝ, ℝ)) (r : ℝ)
    (hf : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < f u) :
    f ∈ gridPathEvent r ↔
      r < sSup ((fun u => |Real.log (f u) - Real.log (f 0)|) '' Set.Icc (0 : ℝ) 1) := by
  -- Positivity makes the logarithmic increment continuous on the compact cell.
  let g : Set.Icc (0 : ℝ) 1 → ℝ := fun u => |Real.log (f u) - Real.log (f 0)|
  have hg : Continuous g := by
    dsimp [g]
    exact (((f.continuous.comp continuous_subtype_val).log
      (fun u => (hf u u.2).ne')).sub continuous_const).abs
  have himage : Set.range g =
      (fun u => |Real.log (f u) - Real.log (f 0)|) '' Set.Icc (0 : ℝ) 1 := by
    ext v
    simp only [Set.mem_range, Set.mem_image, Subtype.exists, g, exists_prop]
  have hb : BddAbove (Set.range g) := (isCompact_range hg).bddAbove
  have hn : (Set.range g).Nonempty := ⟨g ⟨0, by norm_num⟩, ⟨_, rfl⟩⟩
  -- Compactness bounds the image; density detects every strict exceedance.
  rw [← himage, lt_csSup_iff hb hn]
  constructor
  · rintro ⟨u, hu⟩
    exact ⟨g u.1, ⟨u.1, rfl⟩, hu⟩
  · rintro ⟨_, ⟨u, rfl⟩, hu⟩
    have hopen : IsOpen {v : Set.Icc (0 : ℝ) 1 | r < g v} :=
      isOpen_lt continuous_const hg
    obtain ⟨v, hv, hvr⟩ := gridDense_dense.exists_mem_open hopen ⟨u, hu⟩
    exact ⟨⟨v, hv⟩, hvr⟩

private theorem gridCell_measure_eq_reference
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (d : Set.Ioi (0 : ℝ)) (F : Ω → C(ℝ, ℝ)) (r : ℝ)
    (hF : ∀ ω, green_positive (Z ω) → ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < F ω u)
    (hlaw : IdentDistrib F (fun ω => greenGridReferenceSlice (Z ω) d 0) P P) :
    P {ω | ∃ _ : green_positive (Z ω),
      r < sSup ((fun u => |Real.log (F ω u) - Real.log (F ω 0)|) '' Set.Icc (0 : ℝ) 1)} =
    P {ω | ∃ hz : green_positive (Z ω), r < greenGridSpatialOscillation ⟨Z ω, hz⟩ d} := by
  -- On the common positive event, dense evaluations detect the actual supremum.
  have hp := cgh_green_positive_ae P W hW Z hZ
  have hl : {ω | ∃ _ : green_positive (Z ω),
      r < sSup ((fun u => |Real.log (F ω u) - Real.log (F ω 0)|) '' Set.Icc (0 : ℝ) 1)} =ᵐ[P]
      F ⁻¹' gridPathEvent r := by
    filter_upwards [hp] with ω hω
    simp only [Set.mem_preimage]
    exact propext ⟨fun ⟨_, h⟩ => (gridPathEvent_iff (F ω) r (hF ω hω)).2 h,
      fun h => ⟨hω, (gridPathEvent_iff (F ω) r (hF ω hω)).1 h⟩⟩
  have hr : {ω | ∃ hz : green_positive (Z ω),
      r < greenGridSpatialOscillation ⟨Z ω, hz⟩ d} =ᵐ[P]
      (fun ω => greenGridReferenceSlice (Z ω) d 0) ⁻¹' gridPathEvent r := by
    filter_upwards [hp] with ω hω
    simp only [Set.mem_preimage]
    have hf : ∀ u ∈ Set.Icc (0 : ℝ) 1,
        0 < greenGridReferenceSlice (Z ω) d 0 u := by
      intro u _
      simpa only [greenGridReferenceSlice, ContinuousMap.coe_mk, zero_add] using
        hω ⟨(0, 0, (d : ℝ), u), d.2.le⟩
    rw [gridPathEvent_iff _ _ hf]
    apply propext
    constructor
    · rintro ⟨hz, h⟩
      rw [greenGridSpatialOscillation_eq_normalized_log] at h
      exact h
    · intro h
      exact ⟨hω, (greenGridSpatialOscillation_eq_normalized_log ⟨Z ω, hω⟩ d).symm ▸ h⟩
  -- Apply equality in law to the measurable dense-evaluation event.
  rw [measure_congr hl, measure_congr hr]
  exact hlaw.measure_mem_eq (measurableSet_gridPathEvent r)

/-- The terminal cell's guarded strict log-increment event has the exact
reference probability, by `greenGridTerminalSlice_identDistrib` and `lm:Z-grid`. -/
theorem greenGridTerminalSlice_oscillation_measure
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (s x t y : ℝ) (hst : s < t) (r : ℝ) :
    P {ω | ∃ _ : green_positive (Z ω),
      r < sSup ((fun u => |Real.log (GreensCDRP.normalizedGreen (Z ω) 1 s x t (y + u) hst.le) -
        Real.log (GreensCDRP.normalizedGreen (Z ω) 1 s x t y hst.le)|) '' Set.Icc (0 : ℝ) 1)} =
    P {ω | ∃ hz : green_positive (Z ω),
      r < greenGridSpatialOscillation ⟨Z ω, hz⟩ ⟨t - s, sub_pos.mpr hst⟩} := by
  -- The cell path is positive on the common positive event.
  have hp (ω : Ω) (hz : green_positive (Z ω)) (u : ℝ) (_ : u ∈ Set.Icc (0 : ℝ) 1) :
      0 < greenGridTerminalSlice (Z ω) s x t y hst u :=
    hz ⟨(s, x, t, y + u), hst.le⟩
  -- Transfer its law to the reference oscillation at the same threshold.
  simpa only [greenGridTerminalSlice, ContinuousMap.coe_mk, add_zero,
    GreensCDRP.normalizedGreen] using
    gridCell_measure_eq_reference P W hW Z hZ ⟨t - s, sub_pos.mpr hst⟩
      (fun ω => greenGridTerminalSlice (Z ω) s x t y hst) r hp
      (greenGridTerminalSlice_identDistrib P W hW Z hZ s x t y hst)

/-- The source cell's guarded strict log-increment event has the exact
reference probability, by `greenGridSourceSlice_identDistrib` and `lm:Z-grid`. -/
theorem greenGridSourceSlice_oscillation_measure
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (s x t y : ℝ) (hst : s < t) (r : ℝ) :
    P {ω | ∃ _ : green_positive (Z ω),
      r < sSup ((fun u => |Real.log (GreensCDRP.normalizedGreen (Z ω) 1 s (x + u) t y hst.le) -
        Real.log (GreensCDRP.normalizedGreen (Z ω) 1 s x t y hst.le)|) '' Set.Icc (0 : ℝ) 1)} =
    P {ω | ∃ hz : green_positive (Z ω),
      r < greenGridSpatialOscillation ⟨Z ω, hz⟩ ⟨t - s, sub_pos.mpr hst⟩} := by
  -- The cell path is positive on the common positive event.
  have hp (ω : Ω) (hz : green_positive (Z ω)) (u : ℝ) (_ : u ∈ Set.Icc (0 : ℝ) 1) :
      0 < greenGridSourceSlice (Z ω) s x t y hst u :=
    hz ⟨(s, x + u, t, y), hst.le⟩
  -- Transfer its law to the reference oscillation at the same threshold.
  simpa only [greenGridSourceSlice, ContinuousMap.coe_mk, add_zero,
    GreensCDRP.normalizedGreen] using
    gridCell_measure_eq_reference P W hW Z hZ ⟨t - s, sub_pos.mpr hst⟩
      (fun ω => greenGridSourceSlice (Z ω) s x t y hst) r hp
      (greenGridSourceSlice_identDistrib P W hW Z hZ s x t y hst)

end KPZErgodicity

end
