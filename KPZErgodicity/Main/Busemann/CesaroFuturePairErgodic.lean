module

public import KPZErgodicity.Main.Green.StationarySpatialShift
public import KPZErgodicity.Main.Busemann.BrownianRestartProofs
public import KPZErgodicity.Main.Green.StationaryProductErgodic
public import KPZErgodicity.Frozen.Main.ExtendedLaw.IsSpatiallyErgodicFuturePair

@[expose] public section

open MeasureTheory ProbabilityTheory Filter

namespace KPZErgodicity

/-- The terminal-start log profile transforms by a spatially constant term,
by the Green covariance in `stationary_spatial_shift_green_ae`. -/
theorem terminal_start_spatial_shift_log_ae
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
    (lam T : ℝ)
    (V : BrownianStartSample HermiteSobolev.HDual → BrownianStartSolution)
    (hV : ∀ᵐ p ∂P.1.prod BM, is_brownian_start_solution (Z p.1) p.2 lam T (V p))
    (z : ℝ) :
    ∀ᵐ p ∂P.1.prod BM, ∀ (t : Set.Ici T) (x : ℝ),
      Real.log (brownianStartValue T
        (V (HermiteSobolev.dualSymmetry R (.shift 0 z) p.1,
          PathLaws.reanchorPath z p.2)) t t.2 x) =
      Real.log (brownianStartValue T (V p) t t.2 (x + z)) - p.2 z - lam * z := by
  let : IsProbabilityMeasure P.1 := P.property.1
  let θ := fun p : BrownianStartSample HermiteSobolev.HDual =>
    (HermiteSobolev.dualSymmetry R (.shift 0 z) p.1, PathLaws.reanchorPath z p.2)
  have hmp : MeasurePreserving θ (P.1.prod BM) (P.1.prod BM) :=
    stationary_spatial_shift_measurePreserving ι U R P BM hBM z
  -- Transfer the actual solution event to the shifted sample.
  have hg := (Measure.quasiMeasurePreserving_fst (μ := P.1) (ν := BM)).ae
    (stationary_spatial_shift_green_ae ι U R P W hW hrecall Z hZ z)
  filter_upwards [hg, hV, hmp.quasiMeasurePreserving.ae hV] with p hp hv hvθ
  intro t x
  by_cases ht : (t : ℝ) = T
  · -- At the initial time use the explicit Brownian profile.
    have h0 : t = ⟨T, le_rfl⟩ := Subtype.ext ht
    subst t
    have ha : brownianStartValue T (V (θ p)) T le_rfl x =
        (brownianTiltFamily (θ p).2 lam).1 x := by
      simpa only [brownianStartValue, sub_self] using hvθ.1 x
    have hb : brownianStartValue T (V p) T le_rfl (x + z) =
        (brownianTiltFamily p.2 lam).1 (x + z) := by
      simpa only [brownianStartValue, sub_self] using hv.1 (x + z)
    rw [ha, hb]
    simp only [brownianTiltFamily, KPZInvariance.initialProfile, Real.log_exp,
      PathLaws.reanchorPath, ContinuousMap.coe_mk, θ]
    ring
  · -- Translate the Green integral and extract the reanchoring constant.
    have hpos : T < (t : ℝ) := lt_of_le_of_ne t.2 (Ne.symm ht)
    have ha := (brownianStartValue_solution (Z (θ p).1) (θ p).2 lam T
      (V (θ p)) hvθ t hpos x).2.2.2.2.2.2
    have hb := (brownianStartValue_solution (Z p.1) p.2 lam T
      (V p) hv t hpos (x + z)).2.2.2.2.2.2
    have hi : brownianStartValue T (V (θ p)) t t.2 x =
        Real.exp (-p.2 z - lam * z) * brownianStartValue T (V p) t t.2 (x + z) := by
      rw [ha, hb, ← MeasureTheory.integral_const_mul]
      calc
        _ = ∫ y : ℝ, (Real.exp (-p.2 z - lam * z) *
            (GreensCDRP.greenFunction (Z p.1) 1 T (y + z) t (x + z) hpos *
              Real.exp (p.2 (y + z) + lam * (y + z)))) := by
          apply integral_congr_ae
          filter_upwards [] with y
          rw [hp T y t x hpos]
          simp only [brownianTiltFamily, KPZInvariance.initialProfile, θ,
            PathLaws.reanchorPath, ContinuousMap.coe_mk]
          have hexp : Real.exp (p.2 (y + z) - p.2 z + lam * y) =
              Real.exp (-p.2 z - lam * z) * Real.exp (p.2 (y + z) + lam * (y + z)) := by
            rw [← Real.exp_add]
            congr 1
            ring
          rw [hexp]
          ring
        _ = _ := by
          simpa only [brownianTiltFamily, KPZInvariance.initialProfile, ContinuousMap.coe_mk] using
            (integral_add_right_eq_self (μ := volume) (fun y : ℝ => Real.exp (-p.2 z - lam * z) *
              (GreensCDRP.greenFunction (Z p.1) 1 T y t (x + z) hpos *
                Real.exp (p.2 y + lam * y))) z)
    have hvpos : 0 < brownianStartValue T (V p) t t.2 (x + z) := (V p).2 _
    -- Positivity allows taking logarithms.
    rw [hi, Real.log_mul (Real.exp_ne_zero _) (ne_of_gt hvpos), Real.log_exp]
    ring

/-- The terminal-start future pair intertwines each spatial shift almost surely,
using `stationary_spatial_shift_green_ae` and `terminal_start_spatial_shift_log_ae`. -/
theorem terminal_start_futurePair_covariance_ae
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
    (lam T : ℝ)
    (V : BrownianStartSample HermiteSobolev.HDual → BrownianStartSolution)
    (hV : ∀ᵐ p ∂P.1.prod BM, is_brownian_start_solution (Z p.1) p.2 lam T (V p))
    (z : ℝ) :
    ∀ᵐ p ∂P.1.prod BM,
      (brownianFutureGreen (Z (HermiteSobolev.dualSymmetry R (.shift 0 z) p.1)) T,
        finiteStartIncrements T T le_rfl
          (V (HermiteSobolev.dualSymmetry R (.shift 0 z) p.1, PathLaws.reanchorPath z p.2))) =
      futurePairSpatialTranslation T z
        (brownianFutureGreen (Z p.1) T, finiteStartIncrements T T le_rfl (V p)) := by
  let : IsProbabilityMeasure P.1 := P.property.1
  have hg := (Measure.quasiMeasurePreserving_fst (μ := P.1) (ν := BM)).ae
    (stationary_spatial_shift_green_ae ι U R P W hW hrecall Z hZ z)
  filter_upwards [hg, terminal_start_spatial_shift_log_ae ι U R P W hW hrecall Z hZ BM hBM lam T V hV z]
    with p hp hl
  apply Prod.ext
  · -- The Green domain is strictly time ordered, so physical covariance applies throughout.
    ext q
    exact hp q.1.1.1 q.1.1.2.1 q.1.1.2.2.1 q.1.1.2.2.2 q.1.2
  · -- Subtraction cancels the common Brownian and tilt terms.
    ext q
    change (Real.log (brownianStartValue T _ q.2.1 q.2.1.2 q.2.2) -
      Real.log (brownianStartValue T _ q.1.1 q.1.1.2 q.1.2)) =
      (Real.log (brownianStartValue T (V p) q.2.1 q.2.1.2 (q.2.2 + z)) -
      Real.log (brownianStartValue T (V p) q.1.1 q.1.1.2 (q.1.2 + z)))
    have h₂ := hl q.2.1 q.2.2
    have h₁ := hl q.1.1 q.1.2
    linarith only [h₂, h₁]

/-- The terminal-start joint law is invariant under every real spatial shift,
by `terminal_start_futurePair_covariance_ae` and product shift preservation. -/
theorem terminal_start_futurePair_measurePreserving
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
    (lam T : ℝ)
    (V : BrownianStartSample HermiteSobolev.HDual → BrownianStartSolution)
    (hV : ∀ᵐ p ∂P.1.prod BM, is_brownian_start_solution (Z p.1) p.2 lam T (V p))
    (z : ℝ) :
    MeasurePreserving (futurePairSpatialTranslation T z)
      ((P.1.prod BM).map (fun p => (brownianFutureGreen (Z p.1) T,
        finiteStartIncrements T T le_rfl (V p))))
      ((P.1.prod BM).map (fun p => (brownianFutureGreen (Z p.1) T,
        finiteStartIncrements T T le_rfl (V p)))) := by
  let : IsProbabilityMeasure P.1 := P.property.1
  let F := fun p : BrownianStartSample HermiteSobolev.HDual =>
    (brownianFutureGreen (Z p.1) T, finiteStartIncrements T T le_rfl (V p))
  let θ := fun p : BrownianStartSample HermiteSobolev.HDual =>
    (HermiteSobolev.dualSymmetry R (.shift 0 z) p.1, PathLaws.reanchorPath z p.2)
  have hF : AEMeasurable F (P.1.prod BM) :=
    (finite_start_joint_future_law_provider P.1 W hW Z hZ BM hBM lam T T le_rfl V V hV hV).aemeasurable_fst
  have hθ := stationary_spatial_shift_measurePreserving ι U R P BM hBM z
  let g : C(BrownianFutureGreenDomain T, BrownianFutureGreenDomain T) :=
    ⟨fun q => ⟨⟨(q.1.1.1, q.1.1.2.1 + z, q.1.1.2.2.1, q.1.1.2.2.2 + z), q.1.2⟩, q.2⟩, by fun_prop⟩
  let b : C(BrownianFuturePoint T × BrownianFuturePoint T, BrownianFuturePoint T × BrownianFuturePoint T) :=
    ⟨fun q => ((q.1.1, q.1.2 + z), (q.2.1, q.2.2 + z)), by fun_prop⟩
  have htr : Measurable (futurePairSpatialTranslation T z) :=
    ((ContinuousMap.continuous_precomp g).measurable.comp measurable_fst).prodMk
      ((ContinuousMap.continuous_precomp b).measurable.comp measurable_snd)
  refine ⟨htr, ?_⟩
  -- Transport the actual pushforward along the measure-preserving product shift.
  change Measure.map (futurePairSpatialTranslation T z) (Measure.map F (P.1.prod BM)) = _
  rw [AEMeasurable.map_map_of_aemeasurable htr.aemeasurable hF]
  calc
    _ = Measure.map (F ∘ θ) (P.1.prod BM) :=
      Measure.map_congr ((terminal_start_futurePair_covariance_ae ι U R P W hW hrecall Z hZ BM hBM lam T V hV z).mono (fun _ h => h.symm))
    _ = Measure.map F (Measure.map θ (P.1.prod BM)) :=
      (AEMeasurable.map_map_of_aemeasurable (hθ.map_eq.symm ▸ hF) hθ.measurable.aemeasurable).symm
    _ = _ := by rw [hθ.map_eq]

/-- The terminal-start future pair is ergodic under the unit spatial shift, by
`stationary_product_ergodic` and `terminal_start_futurePair_covariance_ae`. -/
theorem terminal_start_futurePair_unit_shift_ergodic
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
    (lam T : ℝ)
    (V : BrownianStartSample HermiteSobolev.HDual → BrownianStartSolution)
    (hV : ∀ᵐ p ∂P.1.prod BM, is_brownian_start_solution (Z p.1) p.2 lam T (V p)) :
    Ergodic (futurePairSpatialTranslation T 1)
      ((P.1.prod BM).map (fun p => (brownianFutureGreen (Z p.1) T,
        finiteStartIncrements T T le_rfl (V p)))) := by
  let : IsProbabilityMeasure P.1 := P.property.1
  let F := fun p : BrownianStartSample HermiteSobolev.HDual =>
    (brownianFutureGreen (Z p.1) T, finiteStartIncrements T T le_rfl (V p))
  let θ := fun p : BrownianStartSample HermiteSobolev.HDual =>
    (HermiteSobolev.dualSymmetry R (.shift 0 1) p.1, PathLaws.reanchorPath 1 p.2)
  have hF : AEMeasurable F (P.1.prod BM) :=
    (finite_start_joint_future_law_provider P.1 W hW Z hZ BM hBM lam T T le_rfl V V hV hV).aemeasurable_fst
  refine ⟨terminal_start_futurePair_measurePreserving ι U R P W hW hrecall Z hZ BM hBM lam T V hV 1, ?_⟩
  refine ⟨?_⟩
  intro A hA hinv
  have hnull : NullMeasurableSet (F ⁻¹' A) (P.1.prod BM) := hF.nullMeasurableSet_preimage hA
  -- Pull the invariant set back; covariance makes its preimage invariant almost everywhere.
  have hin : θ ⁻¹' (F ⁻¹' A) =ᵐ[P.1.prod BM] F ⁻¹' A := by
    filter_upwards [terminal_start_futurePair_covariance_ae ι U R P W hW hrecall Z hZ BM hBM lam T V hV 1] with p hp
    apply propext
    change F (θ p) ∈ A ↔ F p ∈ A
    change F (θ p) = futurePairSpatialTranslation T 1 (F p) at hp
    rw [hp]
    change F p ∈ futurePairSpatialTranslation T 1 ⁻¹' A ↔ F p ∈ A
    rw [hinv]
  have hz := (stationary_product_ergodic ι U R P BM hBM).quasiErgodic.ae_empty_or_univ₀ hnull hin
  -- Transfer the zero-one law to the pair pushforward.
  apply eventuallyEmptyOrUniv_iff'.mpr
  rcases hz with hz | ho
  · left
    apply ae_eq_empty.mpr
    rw [Measure.map_apply_of_aemeasurable hF hA]
    exact ae_eq_empty.mp hz
  · right
    apply (ae_eq_univ_iff_measure_eq hA.nullMeasurableSet).mpr
    rw [Measure.map_apply_of_aemeasurable hF hA, Measure.map_apply_of_aemeasurable hF MeasurableSet.univ]
    simpa only [Set.preimage_univ] using (ae_eq_univ_iff_measure_eq hnull).mp ho

/-- The terminal-start future pair is spatially ergodic, by
`terminal_start_futurePair_unit_shift_ergodic`. -/
theorem terminal_start_futurePair_spatially_ergodic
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
    (lam T : ℝ)
    (V : BrownianStartSample HermiteSobolev.HDual → BrownianStartSolution)
    (hV : ∀ᵐ p ∂P.1.prod BM, is_brownian_start_solution (Z p.1) p.2 lam T (V p)) :
    is_spatially_ergodic_future_pair T
      ((P.1.prod BM).map (fun p => (brownianFutureGreen (Z p.1) T,
        finiteStartIncrements T T le_rfl (V p)))) := by
  let : IsProbabilityMeasure P.1 := P.property.1
  let F := fun p : BrownianStartSample HermiteSobolev.HDual =>
    (brownianFutureGreen (Z p.1) T, finiteStartIncrements T T le_rfl (V p))
  have hF : AEMeasurable F (P.1.prod BM) :=
    (finite_start_joint_future_law_provider P.1 W hW Z hZ BM hBM lam T T le_rfl V V hV hV).aemeasurable_fst
  let : IsProbabilityMeasure ((P.1.prod BM).map F) := (Measure.isProbabilityMeasure_map_iff hF).2 inferInstance
  -- An all-shifts invariant set is invariant under the unit shift.
  intro A hA hinv
  exact (terminal_start_futurePair_unit_shift_ergodic ι U R P W hW hrecall Z hZ BM hBM lam T V hV).toPreErgodic.prob_eq_zero_or_one hA (hinv 1)

end KPZErgodicity

end
