module

public import KPZErgodicity.Main.Green.StationaryMean
public import KPZErgodicity.Main.Green.StationaryTiltLaw

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace KPZErgodicity

-- Finite source evaluations and chaos covariance determine the continuous slice law.
private theorem green_source_slice_time_shift_law_at
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z) (s r : ℝ) (hr : 0 < r) (x : ℝ) :
    IdentDistrib
      (fun ω => (⟨fun y => Z ω (⟨(s, y, s + r, x), (le_add_of_nonneg_right hr.le)⟩, 1),
        (Z ω).continuous.comp (by fun_prop)⟩ : C(ℝ, ℝ)))
      (fun ω => (⟨fun y => Z ω (⟨(0, y, r, x), hr.le⟩, 1),
        (Z ω).continuous.comp (by fun_prop)⟩ : C(ℝ, ℝ))) P P := by
  classical
  let K (a : ℝ) (ω : Ω) : C(ℝ, ℝ) :=
    ⟨fun y => Z ω (⟨(a, y, a + r, x), le_add_of_nonneg_right hr.le⟩, 1),
      (Z ω).continuous.comp (by fun_prop)⟩
  have hKm (a : ℝ) : Measurable (K a) :=
    (ContinuousMap.continuous_precomp
      (⟨fun y => ((⟨(a, y, a + r, x), le_add_of_nonneg_right hr.le⟩ :
        ↥GreensCDRP.timeOrderedQuadruples), (1 : ℝ)), by fun_prop⟩ :
        C(ℝ, ↥GreensCDRP.timeOrderedQuadruples × ℝ))).measurable.comp hZ.1
  have hdata := hZ
  obtain ⟨_, I, hI, hpoint⟩ := hdata
  have hlaw : IdentDistrib (K s) (K 0) P P := by
    apply PathLaws.identDistrib_continuous_of_fin_eval (hKm s).aemeasurable (hKm 0).aemeasurable
    intro n y
    -- Choose only the chaos sums supplied by the accepted Green characterization.
    have hbase (i : Fin n) := (hpoint 0 (y i) r x 1 hr.le).1 hr
    have hshift (i : Fin n) := (hpoint s (y i) (s + r) x 1
      (le_add_of_nonneg_right hr.le)).1 (lt_add_of_pos_right s hr)
    choose V hV he using hbase
    choose VS hVS heS using hshift
    have hVS' (i : Fin n) : GreensCDRP.HasChaosSeriesSum P I 1
        (fun k q => GreensCDRP.rhoK k (0 + s) (y i + 0) (r + s) (x + 0) q /
          GreensCDRP.heat ((r + s) - (0 + s)) ((x + 0) - (y i + 0))) (VS i) := by
      simpa only [zero_add, add_zero, add_comm r s] using hVS i
    -- The same finite time shift transports every chaos sum at once.
    have hc := (GreensCDRP.Provider.chaos_shift_covariance Ω P W I n
      (fun _ => 0) y (fun _ => r) (fun _ => x) (fun _ => 1) s 0 V VS hW
      (fun k _ => hI k) (fun _ => hr) hV hVS').1.1
    -- Intersect the finitely many almost-everywhere Green representations.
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

/-- The moving-origin height law follows from `StationaryMean.green_source_slice_time_shift_law`
by the same finite-evaluation argument; see `runs/KM-PROVE-BROWNIAN-EXIT/spatial-approach.md`. -/
theorem brownian_start_height_time_origin_law
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (s r : ℝ) (hr : 0 < r) (lam x : ℝ)
    (VS V0 : BrownianStartSample Ω → BrownianStartSolution)
    (hVS : ∀ᵐ p ∂P.prod BM, is_brownian_start_solution (Z p.1) p.2 lam s (VS p))
    (hV0 : ∀ᵐ p ∂P.prod BM, is_brownian_start_solution (Z p.1) p.2 lam 0 (V0 p)) :
    IdentDistrib
      (fun p => Real.log (brownianStartValue s (VS p) (s + r)
        (le_add_of_nonneg_right hr.le) x))
      (fun p => Real.log (brownianStartValue 0 (V0 p) r hr.le x))
      (P.prod BM) (P.prod BM) := by
  let K (a : ℝ) (ω : Ω) : C(ℝ, ℝ) :=
    ⟨fun y => Z ω (⟨(a, y, a + r, x), le_add_of_nonneg_right hr.le⟩, 1),
      (Z ω).continuous.comp (by fun_prop)⟩
  have hKm (a : ℝ) : Measurable (K a) :=
    (ContinuousMap.continuous_precomp
      (⟨fun y => ((⟨(a, y, a + r, x), le_add_of_nonneg_right hr.le⟩ :
        ↥GreensCDRP.timeOrderedQuadruples), (1 : ℝ)), by fun_prop⟩ :
        C(ℝ, ↥GreensCDRP.timeOrderedQuadruples × ℝ))).measurable.comp hZ.1
  have hslice : IdentDistrib (K s) (K 0) P P := by
    simpa only [K, zero_add] using
      green_source_slice_time_shift_law_at P W hW Z hZ s r hr x
  -- Adjoin the same independent Brownian coordinate to the shifted Green law.
  have hpair := StationaryMean.identDistrib_prod_snd P BM (K s) (K 0) (hKm s) (hKm 0) hslice
  have hkernel : Measurable (fun v : (C(ℝ, ℝ) × C(ℝ, ℝ)) × ℝ =>
      GreensCDRP.heat r (x - v.2) * v.1.1 v.2 * Real.exp (v.1.2 v.2 + lam * v.2)) := by
    have hm1 : Measurable (fun v : (C(ℝ, ℝ) × C(ℝ, ℝ)) × ℝ => v.1.1 v.2) :=
      continuous_eval.measurable.comp
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
    have hm2 : Measurable (fun v : (C(ℝ, ℝ) × C(ℝ, ℝ)) × ℝ => v.1.2 v.2) :=
      continuous_eval.measurable.comp
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
    exact (((GreensCDRP.HeatKernel.continuous_heat_space r).measurable.comp
      (measurable_const.sub measurable_snd)).mul hm1).mul (hm2.add (measurable_snd.const_mul lam)).exp
  -- Integrate the measurable kernel with the tilted Brownian weight.
  have hreadout : Measurable (fun v : C(ℝ, ℝ) × C(ℝ, ℝ) =>
      Real.log (∫ y, GreensCDRP.heat r (x - y) * v.1 y * Real.exp (v.2 y + lam * y))) :=
    hkernel.stronglyMeasurable.integral_prod_right'.measurable.log
  have htest := hpair.comp hreadout
  -- The physical relation identifies the readout, including its spatial integrability.
  have hphysical (a : ℝ) (V : BrownianStartSample Ω → BrownianStartSolution)
      (hV : ∀ᵐ p ∂P.prod BM, is_brownian_start_solution (Z p.1) p.2 lam a (V p)) :
      (fun p => Real.log (∫ y, GreensCDRP.heat r (x - y) * K a p.1 y * Real.exp (p.2 y + lam * y)))
        =ᵐ[P.prod BM] (fun p => Real.log (brownianStartValue a (V p) (a + r)
          (le_add_of_nonneg_right hr.le) x)) := by
    filter_upwards [hV] with p hp
    have hv := brownianStartValue_solution (Z p.1) p.2 lam a (V p) hp (a + r)
      (lt_add_of_pos_right a hr) x
    apply congrArg Real.log
    rw [hv.2.2.2.2.2.2]
    apply integral_congr_ae
    filter_upwards [] with y
    change GreensCDRP.heat r (x - y) *
      Z p.1 (⟨(a, y, a + r, x), le_add_of_nonneg_right hr.le⟩, 1) * Real.exp (p.2 y + lam * y) =
      (GreensCDRP.heat ((a + r) - a) (x - y) *
        Z p.1 (⟨(a, y, a + r, x), le_add_of_nonneg_right hr.le⟩, 1)) *
          Real.exp (p.2 y + lam * y)
    rw [add_sub_cancel_left]
  have hleft := hphysical s VS hVS
  have hright := hphysical 0 V0 hV0
  simp only [zero_add] at hright
  exact (IdentDistrib.of_ae_eq htest.aemeasurable_fst hleft).symm.trans
    (htest.trans (IdentDistrib.of_ae_eq htest.aemeasurable_snd hright))

/-- Compose `brownian_start_height_time_origin_law` with
`stationary_brownian_start_tilt_law`; see `runs/KM-PROVE-BROWNIAN-EXIT/spatial-approach.md`. -/
theorem brownian_start_height_time_origin_tilt_law
    (ι : HermiteSobolev.Inclusion) (U : HermiteSobolev.L2Actions)
    (R : HermiteSobolev.TestActions ι U) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (s r : ℝ) (hr : 0 < r) (lam x : ℝ)
    (VS V0 Vzero : BrownianStartSample HermiteSobolev.HDual → BrownianStartSolution)
    (hVS : ∀ᵐ p ∂P.1.prod BM, is_brownian_start_solution (Z p.1) p.2 lam s (VS p))
    (hV0 : ∀ᵐ p ∂P.1.prod BM, is_brownian_start_solution (Z p.1) p.2 lam 0 (V0 p))
    (hVzero : ∀ᵐ p ∂P.1.prod BM, is_brownian_start_solution (Z p.1) p.2 0 0 (Vzero p)) :
    IdentDistrib
      (fun p => Real.log (brownianStartValue s (VS p) (s + r)
        (le_add_of_nonneg_right hr.le) x))
      (fun p => Real.log (brownianStartValue 0 (Vzero p) r hr.le (x + lam * r)) +
        lam * x + lam ^ 2 * r / 2) (P.1.prod BM) (P.1.prod BM) := by
  let : IsProbabilityMeasure P.1 := P.property.1
  -- The time-origin law and the tilt law share the explicit tilted solution V0.
  exact (brownian_start_height_time_origin_law P.1 W hW Z hZ BM s r hr lam x
    VS V0 hVS hV0).trans
    (stationary_brownian_start_tilt_law ι U R P W hW hrecall Z hZ BM hBM
      lam V0 Vzero hV0 hVzero ⟨r, hr.le⟩ x)

end KPZErgodicity

end
