module

public import KPZErgodicity.Main.Green.StationaryMean
public import KPZErgodicity.Main.Busemann.BrownianRestartProofs

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace KPZErgodicity

/-- Finite spatial increments restart jointly with one fresh solution, by
`finite_start_joint_future_law_provider`; compare
`stationary_brownian_start_height_increment_law` and
`runs/KM-PROVE-BROWNIAN-EXIT/spatial-approach.md`. -/
theorem stationary_brownian_start_joint_restart
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (U V : BrownianStartSample Ω → BrownianStartSolution)
    (t : Set.Ici (0 : ℝ)) (r : ℝ) (hr : 0 < r)
    (hU : ∀ᵐ p ∂P.prod BM, is_brownian_start_solution (Z p.1) p.2 0 0 (U p))
    (hV : ∀ᵐ p ∂P.prod BM, is_brownian_start_solution (Z p.1) p.2 0 t (V p))
    (m : ℕ) (x : Fin m → ℝ) :
    IdentDistrib
      (fun p i => Real.log (brownianStartValue 0 (U p) (t + r) (add_nonneg t.2 hr.le) (x i)) -
        Real.log (brownianStartValue 0 (U p) t t.2 (x i)))
      (fun p i => Real.log (brownianStartValue t (V p) (t + r)
        (le_add_of_nonneg_right hr.le) (x i)) - p.2 (x i)) (P.prod BM) (P.prod BM) := by
  -- Evaluate all endpoints in the same joint future law.
  have hjoint := finite_start_joint_future_law_provider P W hW Z hZ BM hBM
    0 0 t t.2 U V hU hV
  have heval : Measurable (fun a : C(BrownianFutureGreenDomain t, ℝ) ×
      FiniteStartIncrementPath t => fun i : Fin m => a.2
        ((⟨t, le_rfl⟩, x i), (⟨t + r, le_add_of_nonneg_right hr.le⟩, x i))) :=
    measurable_pi_iff.mpr fun i => (ContinuousMap.measurable_eval _).comp measurable_snd
  have hstep := hjoint.comp heval
  change IdentDistrib
    (fun p i => Real.log (brownianStartValue 0 (U p) (t + r) (add_nonneg t.2 hr.le) (x i)) -
      Real.log (brownianStartValue 0 (U p) t t.2 (x i)))
    (fun p i => Real.log (brownianStartValue t (V p) (t + r)
      (le_add_of_nonneg_right hr.le) (x i)) -
      Real.log (brownianStartValue t (V p) t le_rfl (x i))) (P.prod BM) (P.prod BM) at hstep
  -- The fresh initial profile is the same Brownian path at every site.
  have hinit : (fun p i => Real.log (brownianStartValue t (V p) (t + r)
        (le_add_of_nonneg_right hr.le) (x i)) -
        Real.log (brownianStartValue t (V p) t le_rfl (x i)))
      =ᵐ[P.prod BM] (fun p i => Real.log (brownianStartValue t (V p) (t + r)
        (le_add_of_nonneg_right hr.le) (x i)) - p.2 (x i)) := by
    filter_upwards [hV] with p hp
    funext i
    rw [brownian_start_initial_height (Z p.1) p.2 0 t (V p) hp (x i), zero_mul, add_zero]
  exact hstep.trans (IdentDistrib.of_ae_eq hstep.aemeasurable_snd hinit)


private theorem joint_green_source_slice_shift
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (s r : ℝ) (hr : 0 < r) (m : ℕ) (x : Fin m → ℝ) :
    IdentDistrib
      (fun ω => (⟨fun v : ℝ × Fin m => Z ω
        (⟨(s, v.1, s + r, x v.2), le_add_of_nonneg_right hr.le⟩, 1),
        (Z ω).continuous.comp (by fun_prop)⟩ : C(ℝ × Fin m, ℝ)))
      (fun ω => (⟨fun v : ℝ × Fin m => Z ω
        (⟨(0, v.1, r, x v.2), hr.le⟩, 1),
        (Z ω).continuous.comp (by fun_prop)⟩ : C(ℝ × Fin m, ℝ))) P P := by
  classical
  let K (a : ℝ) (ω : Ω) : C(ℝ × Fin m, ℝ) :=
    ⟨fun v => Z ω (⟨(a, v.1, a + r, x v.2), le_add_of_nonneg_right hr.le⟩, 1),
      (Z ω).continuous.comp (by fun_prop)⟩
  have hKm (a : ℝ) : Measurable (K a) :=
    (ContinuousMap.continuous_precomp
      (⟨fun v : ℝ × Fin m => ((⟨(a, v.1, a + r, x v.2),
        le_add_of_nonneg_right hr.le⟩ : ↥GreensCDRP.timeOrderedQuadruples), (1 : ℝ)),
        by fun_prop⟩ : C(ℝ × Fin m, ↥GreensCDRP.timeOrderedQuadruples × ℝ))).measurable.comp hZ.1
  obtain ⟨_, I, hI, hpoint⟩ := hZ
  have hlaw : IdentDistrib (K s) (K 0) P P := by
    apply PathLaws.identDistrib_continuous_of_fin_eval (hKm s).aemeasurable (hKm 0).aemeasurable
    intro n y
    -- One common source-time shift applies to every target coordinate.
    have hbase (i : Fin n) := (hpoint 0 (y i).1 r (x (y i).2) 1 hr.le).1 hr
    have hshift (i : Fin n) := (hpoint s (y i).1 (s + r) (x (y i).2) 1
      (le_add_of_nonneg_right hr.le)).1 (lt_add_of_pos_right s hr)
    choose V hV he using hbase
    choose VS hVS heS using hshift
    have hVS' (i : Fin n) : GreensCDRP.HasChaosSeriesSum P I 1
        (fun k q => GreensCDRP.rhoK k (0 + s) ((y i).1 + 0) (r + s)
          (x (y i).2 + 0) q /
          GreensCDRP.heat ((r + s) - (0 + s)) ((x (y i).2 + 0) - ((y i).1 + 0))) (VS i) := by
      simpa only [zero_add, add_zero, add_comm r s] using hVS i
    have hc := (GreensCDRP.Provider.chaos_shift_covariance Ω P W I n
      (fun _ => 0) (fun i => (y i).1) (fun _ => r) (fun i => x (y i).2)
      (fun _ => 1) s 0 V VS hW (fun k _ => hI k) (fun _ => hr) hV hVS').1.1
    have hleft : (fun ω i => K s ω (y i)) =ᵐ[P] (fun ω i => 1 + VS i ω) := by
      filter_upwards [ae_all_iff.mpr heS] with ω hω
      funext i
      exact hω i
    have hright : (fun ω i => K 0 ω (y i)) =ᵐ[P] (fun ω i => 1 + V i ω) := by
      filter_upwards [ae_all_iff.mpr he] with ω hω
      funext i
      simpa only [K, zero_add, ContinuousMap.coe_mk] using hω i
    have hm (a : ℝ) : AEMeasurable (fun ω i => K a ω (y i)) P :=
      (measurable_pi_iff.mpr fun i => (ContinuousMap.measurable_eval (y i)).comp (hKm a)).aemeasurable
    exact (IdentDistrib.of_ae_eq (hm s) hleft).trans
      (hc.trans (IdentDistrib.of_ae_eq (hm 0) hright).symm)
  simpa only [K, zero_add] using hlaw


private theorem fresh_joint_shift
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (s r : ℝ) (hr : 0 < r) (m : ℕ) (x : Fin m → ℝ)
    (VS V0 : BrownianStartSample Ω → BrownianStartSolution)
    (hVS : ∀ᵐ p ∂P.prod BM, is_brownian_start_solution (Z p.1) p.2 0 s (VS p))
    (hV0 : ∀ᵐ p ∂P.prod BM, is_brownian_start_solution (Z p.1) p.2 0 0 (V0 p)) :
    IdentDistrib
      (fun p i => Real.log (brownianStartValue s (VS p) (s + r)
        (le_add_of_nonneg_right hr.le) (x i)) - p.2 (x i))
      (fun p i => Real.log (brownianStartValue 0 (V0 p) r hr.le (x i)) - p.2 (x i))
      (P.prod BM) (P.prod BM) := by
  let K (a : ℝ) (ω : Ω) : C(ℝ × Fin m, ℝ) :=
    ⟨fun v => Z ω (⟨(a, v.1, a + r, x v.2), le_add_of_nonneg_right hr.le⟩, 1),
      (Z ω).continuous.comp (by fun_prop)⟩
  have hKm (a : ℝ) : Measurable (K a) :=
    (ContinuousMap.continuous_precomp
      (⟨fun v : ℝ × Fin m => ((⟨(a, v.1, a + r, x v.2),
        le_add_of_nonneg_right hr.le⟩ : ↥GreensCDRP.timeOrderedQuadruples), (1 : ℝ)),
        by fun_prop⟩ : C(ℝ × Fin m, ↥GreensCDRP.timeOrderedQuadruples × ℝ))).measurable.comp hZ.1
  have hslice : IdentDistrib (K s) (K 0) P P := by
    simpa only [K, zero_add] using joint_green_source_slice_shift P W hW Z hZ s r hr m x
  -- Adjoin one common independent Brownian path to the whole slice.
  have hpair := StationaryMean.identDistrib_prod_snd P BM (K s) (K 0) (hKm s) (hKm 0) hslice
  have hkernel (i : Fin m) : Measurable (fun v : (C(ℝ × Fin m, ℝ) × C(ℝ, ℝ)) × ℝ =>
      GreensCDRP.heat r (x i - v.2) * v.1.1 (v.2, i) * Real.exp (v.1.2 v.2)) := by
    have hm1 : Measurable (fun v : (C(ℝ × Fin m, ℝ) × C(ℝ, ℝ)) × ℝ => v.1.1 (v.2, i)) :=
      continuous_eval.measurable.comp
        ((measurable_fst.comp measurable_fst).prodMk (measurable_snd.prodMk measurable_const))
    have hm2 : Measurable (fun v : (C(ℝ × Fin m, ℝ) × C(ℝ, ℝ)) × ℝ => v.1.2 v.2) :=
      continuous_eval.measurable.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
    exact (((GreensCDRP.HeatKernel.continuous_heat_space r).measurable.comp
      (measurable_const.sub measurable_snd)).mul hm1).mul hm2.exp
  have hreadout : Measurable (fun v : C(ℝ × Fin m, ℝ) × C(ℝ, ℝ) => fun i =>
      Real.log (∫ y, GreensCDRP.heat r (x i - y) * v.1 (y, i) * Real.exp (v.2 y)) - v.2 (x i)) :=
    measurable_pi_iff.mpr fun i =>
      (hkernel i).stronglyMeasurable.integral_prod_right'.measurable.log.sub
        ((ContinuousMap.measurable_eval (x i)).comp measurable_snd)
  have htest := hpair.comp hreadout
  -- Physical integral identities hold simultaneously over the finite vector.
  have hphysical (a : ℝ) (V : BrownianStartSample Ω → BrownianStartSolution)
      (hV : ∀ᵐ p ∂P.prod BM, is_brownian_start_solution (Z p.1) p.2 0 a (V p)) :
      (fun p i => Real.log (∫ y, GreensCDRP.heat r (x i - y) * K a p.1 (y, i) * Real.exp (p.2 y)) - p.2 (x i))
        =ᵐ[P.prod BM] (fun p i => Real.log (brownianStartValue a (V p) (a + r)
          (le_add_of_nonneg_right hr.le) (x i)) - p.2 (x i)) := by
    filter_upwards [hV] with p hp
    funext i
    have hv := brownianStartValue_solution (Z p.1) p.2 0 a (V p) hp (a + r)
      (lt_add_of_pos_right a hr) (x i)
    congr 1
    apply congrArg Real.log
    rw [hv.2.2.2.2.2.2]
    apply integral_congr_ae
    filter_upwards [] with y
    change GreensCDRP.heat r (x i - y) *
      Z p.1 (⟨(a, y, a + r, x i), le_add_of_nonneg_right hr.le⟩, 1) * Real.exp (p.2 y) =
      (GreensCDRP.heat ((a + r) - a) (x i - y) *
        Z p.1 (⟨(a, y, a + r, x i), le_add_of_nonneg_right hr.le⟩, 1)) *
          Real.exp (p.2 y + 0 * y)
    rw [add_sub_cancel_left, zero_mul, add_zero]
  have hleft := hphysical s VS hVS
  have hright := hphysical 0 V0 hV0
  simp only [zero_add] at hright
  exact (IdentDistrib.of_ae_eq htest.aemeasurable_fst hleft).symm.trans
    (htest.trans (IdentDistrib.of_ae_eq htest.aemeasurable_snd hright))


/-- Finite spatial vectors of Brownian-start height increments have a stationary
law, using `finite_start_joint_future_law_provider` and extending
`stationary_brownian_start_height_increment_law`; see
`runs/KM-PROVE-BROWNIAN-EXIT/spatial-approach.md`. -/
theorem stationary_brownian_start_joint_height_increment_law
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (U : BrownianStartSample Ω → BrownianStartSolution)
    (hU : ∀ᵐ p ∂P.prod BM, is_brownian_start_solution (Z p.1) p.2 0 0 (U p))
    (t : Set.Ici (0 : ℝ)) (r : ℝ) (hr : 0 < r) (m : ℕ) (x : Fin m → ℝ) :
    IdentDistrib
      (fun p i => Real.log (brownianStartValue 0 (U p) (t + r) (add_nonneg t.2 hr.le) (x i)) -
        Real.log (brownianStartValue 0 (U p) t t.2 (x i)))
      (fun p i => Real.log (brownianStartValue 0 (U p) r hr.le (x i)) -
        Real.log (brownianStartValue 0 (U p) 0 (by norm_num) (x i))) (P.prod BM) (P.prod BM) := by
  obtain ⟨V, _, hV⟩ := exists_measurable_brownian_start_family_provider P W hW Z hZ BM hBM
  let VT := V (t, 0)
  have hVT : ∀ᵐ p ∂P.prod BM, is_brownian_start_solution (Z p.1) p.2 0 t (VT p) := hV t 0
  -- Restart jointly, then shift the common Green slice and Brownian path.
  have hrestart := stationary_brownian_start_joint_restart P W hW Z hZ BM hBM U VT t r hr hU hVT m x
  have hshift := fresh_joint_shift P W hW Z hZ BM t r hr m x VT U hVT hU
  have hinit : (fun p i => Real.log (brownianStartValue 0 (U p) r hr.le (x i)) - p.2 (x i))
      =ᵐ[P.prod BM] (fun p i => Real.log (brownianStartValue 0 (U p) r hr.le (x i)) -
        Real.log (brownianStartValue 0 (U p) 0 (by norm_num) (x i))) := by
    filter_upwards [hU] with p hp
    funext i
    rw [brownian_start_initial_height (Z p.1) p.2 0 0 (U p) hp (x i), zero_mul, add_zero]
  exact hrestart.trans (hshift.trans (IdentDistrib.of_ae_eq hshift.aemeasurable_snd hinit))

/-- Integer-site unit increments have the stationary joint law supplied by
`stationary_brownian_start_joint_height_increment_law`, itself using
`finite_start_joint_future_law_provider` and
`stationary_brownian_start_height_increment_law`; see
`runs/KM-PROVE-BROWNIAN-EXIT/spatial-approach.md`. -/
theorem stationary_brownian_start_integer_joint_increment_law
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω) (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (U : BrownianStartSample Ω → BrownianStartSolution)
    (hU : ∀ᵐ p ∂P.prod BM, is_brownian_start_solution (Z p.1) p.2 0 0 (U p))
    (k m : ℕ) (x : Fin m → ℤ) :
    IdentDistrib
      (fun p i => Real.log (brownianStartValue 0 (U p) ((k : ℝ) + 1) (by positivity) (x i)) -
        Real.log (brownianStartValue 0 (U p) k (by positivity) (x i)))
      (fun p i => Real.log (brownianStartValue 0 (U p) 1 (by norm_num) (x i)) -
        Real.log (brownianStartValue 0 (U p) 0 (by norm_num) (x i))) (P.prod BM) (P.prod BM) := by
  exact stationary_brownian_start_joint_height_increment_law P W hW Z hZ BM hBM U hU
    ⟨k, Nat.cast_nonneg k⟩ 1 (by norm_num) m (fun i => x i)

end KPZErgodicity

end
