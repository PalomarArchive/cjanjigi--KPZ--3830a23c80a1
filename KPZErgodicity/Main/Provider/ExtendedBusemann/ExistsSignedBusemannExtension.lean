module

public import KPZErgodicity.Main.Busemann.DenseSignedTimeRecovery
public import KPZErgodicity.Main.Busemann.DenseSpatialSideProfiles
public import KPZErgodicity.Main.Busemann.CesaroLimitCocycle
public import KPZErgodicity.Main.Busemann.CesaroDenseSlopeOrder
public import KPZErgodicity.Main.Busemann.CesaroDenseRealRecovery
public import KPZErgodicity.Main.Busemann.CesaroSignedMeasurability
public import KPZErgodicity.Main.Busemann.CesaroSignedSpatialLaw
public import KPZErgodicity.Main.Busemann.SignedRealSlopeLimits
public import KPZErgodicity.Frozen.Main.SignedCocycle.SignedSpatialIncrements
public import KPZErgodicity.Frozen.Main.SignedCocycle.EqualSignDomain
public import KPZErgodicity.Main.Shape.CghSpatialShift
public import KPZErgodicity.Frozen.Main.ExtendedLaw.ExtendedPastCocycles
public import KPZErgodicity.Frozen.Main.ExtendedLaw.ExtendedFutureNoise
public import KPZErgodicity.Frozen.Main.ExtendedLaw.ExtendedTranslation
public import KPZErgodicity.Main.Busemann.CesaroSignedArbitraryTiltIdentification

@[expose] public section

namespace KPZErgodicity

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

/-- The simultaneous pinned profiles and their continuous recovery cocycles from
`exists_dense_spatial_side_profiles` and `exists_dense_signed_time_recovery`. -/
theorem signed_extension_profiles_and_cocycles (D : Set ℝ) (hdense : Dense D)
    (z : GreensCDRP.NormalizedGreenFunction) (hz : green_positive z)
    (c : DenseSlopeIndex D → ContinuousCocycle)
    (hadd : ∀ (mu : DenseSlopeIndex D) (x y z : ℝ × ℝ),
      c mu (x,y) + c mu (y,z) = c mu (x,z))
    (horder : ∀ t x y : ℝ, x ≤ y → Monotone (fun mu => c mu ((t,x),(t,y))))
    (hrec : ∀ (mu : DenseSlopeIndex D) (r t y : ℝ) (hrt : r < t),
      Integrable (signedRecoveryIntegrand z (c mu) r 0 r t y hrt) ∧
      (∫ w, signedRecoveryIntegrand z (c mu) r 0 r t y hrt w) =
        Real.exp (c mu ((r,0),(t,y)))) :
    ∃ (F : ℝ → ℝ → BusemannSign → C(ℝ, ℝ))
      (b : ℝ → BusemannSign → ContinuousCocycle),
      (∀ t lam sig, F t lam sig 0 = 0) ∧
      (∀ t lam sig x y, dense_signed_limit D c lam sig ((t,x),(t,y))
        (F t lam sig y - F t lam sig x)) ∧
      (∀ t x y mu lam, x ≤ y → mu < lam →
        (F t mu .minus y - F t mu .minus x ≤ F t mu .plus y - F t mu .plus x) ∧
        (F t mu .plus y - F t mu .plus x ≤ F t lam .minus y - F t lam .minus x) ∧
        (F t lam .minus y - F t lam .minus x ≤ F t lam .plus y - F t lam .plus x) ∧
        (F t mu .plus x - F t mu .plus y ≤ F t mu .minus x - F t mu .minus y) ∧
        (F t lam .minus x - F t lam .minus y ≤ F t mu .plus x - F t mu .plus y) ∧
        (F t lam .plus x - F t lam .plus y ≤ F t lam .minus x - F t lam .minus y)) ∧
      (∀ lam sig q, dense_signed_limit D c lam sig q (b lam sig q)) ∧
      (∀ lam sig x y w, b lam sig (x,y) + b lam sig (y,w) = b lam sig (x,w)) ∧
      (∀ lam sig x, b lam sig (x,x) = 0) ∧
      (∀ lam sig x y, b lam sig (x,y) = -b lam sig (y,x)) ∧
      (∀ lam sig r x y, b lam sig ((r,x),(r,y)) = F r lam sig y - F r lam sig x) ∧
      (∀ lam sig r s t x y (hrs : r < s) (hrt : r < t),
        b lam sig ((s,x),(t,y)) =
          Real.log (∫ w, GreensCDRP.sheGreen z 1 ⟨(r,w,t,y), hrt⟩ * Real.exp (F r lam sig w)) -
          Real.log (∫ w, GreensCDRP.sheGreen z 1 ⟨(r,w,s,x), hrs⟩ * Real.exp (F r lam sig w))) ∧
      (∀ lam sig r s x t y (hrt : r < t),
        let g := signedRecoveryIntegrand z (b lam sig) s x r t y hrt
        Integrable g ∧ 0 < ∫ w, g w ∧
          Real.exp (b lam sig ((s,x),(t,y))) = ∫ w, g w ∧
          b lam sig ((s,x),(t,y)) = Real.log (∫ w, g w)) ∧
      (∀ lam sig s x t y (hst : s < t), is_signed_time_extension z (b lam sig) s x t y hst) ∧
      ∀ lam sig r a s x t y (hrs : r < s) (hrt : r < t),
        let gs := signedRecoveryIntegrand z (b lam sig) r a r s x hrs
        let gt := signedRecoveryIntegrand z (b lam sig) r a r t y hrt
        Integrable gs ∧ 0 < ∫ w, gs w ∧ Integrable gt ∧ 0 < ∫ w, gt w ∧
          b lam sig ((s,x),(t,y)) = Real.log (∫ w, gt w) - Real.log (∫ w, gs w) := by
  classical
  -- Choose the pinned profiles simultaneously at every time and slope.
  obtain ⟨F, hpin, hlim, hord⟩ := exists_dense_spatial_side_profiles D hdense c hadd horder
  -- Each pair of slope and sign has a continuous recovery cocycle on those profiles.
  choose b hb using fun lam sig =>
    exists_dense_signed_time_recovery D hdense z hz c hadd horder hrec lam sig
      (fun r => F r lam sig) (fun r => hpin r lam sig)
      (fun r x y => hlim r lam sig x y)
  refine ⟨F, b, hpin, hlim, hord, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro lam sig q; exact (hb lam sig).1 q
  · intro lam sig x y w; exact (hb lam sig).2.1 x y w
  · intro lam sig x; exact (hb lam sig).2.2.1 x
  · intro lam sig x y; exact (hb lam sig).2.2.2.1 x y
  · intro lam sig r x y; exact (hb lam sig).2.2.2.2.1 r x y
  · intro lam sig r s t x y hrs hrt
    exact (hb lam sig).2.2.2.2.2.1 r s t x y hrs hrt
  · intro lam sig r s x t y hrt
    exact (hb lam sig).2.2.2.2.2.2.1 r s x t y hrt
  · intro lam sig s x t y hst
    exact (hb lam sig).2.2.2.2.2.2.2.1 s x t y hst
  · intro lam sig r a s x t y hrs hrt
    exact (hb lam sig).2.2.2.2.2.2.2.2 r a s x t y hrs hrt

/-- On the actual completed law, `cesaro_limit_cocycle_completed_ae`,
`cesaro_limit_slope_order_completed_ae`, `extended_dense_real_recovery_ae`,
and `cgh_green_positive_ae` give one measurable event and a measurable
signed family with the literal dense limits. The fixed-time side equality and
Brownian laws use `extended_signed_spatial_sides_ae_eq` and
`cesaro_signed_arbitrary_tilt_spatial_law` and its right-side companion;
real-slope limits use `signed_real_slope_limits_of_anchored_recovery`. -/
theorem signed_extension_common_event
    (ι : HermiteSobolev.Inclusion) (V : HermiteSobolev.L2Actions)
    (R : HermiteSobolev.TestActions ι V) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (D : Set ℝ) [Countable D] (hdense : Dense D)
    (ν : Measure (ExtendedSpace HermiteSobolev.HDual D))
    (hconstructed :
    ∃ (U : BrownianStartFamily HermiteSobolev.HDual)
      (hreadout : ∀ (T : ℝ) (Q : Set.Iic T),
        AEMeasurable (finiteStartLawReadout D T U Q) (P.1.prod BM))
      (hkernel : ∀ T : ℝ,
        Measurable (fun Q => finiteStartLaw P.1 BM D T U Q (hreadout T Q))),
      (∀ S lam : ℝ, ∀ᵐ p ∂P.1.prod BM,
        is_brownian_start_solution (Z p.1) p.2 lam S (U (S, lam) p)) ∧
      ∃ (S : ℕ → ℝ),
        IsProbabilityMeasure ν ∧ Tendsto S atTop atBot ∧
        (∀ (T : ℝ) (Q : Set.Iio T),
          IsProbabilityMeasure (finiteStartCesaroLaw P.1 BM D T U
            (hreadout T) (hkernel T) Q)) ∧
        (∀ T : ℝ, cesaro_weak_convergence P.1 BM D T U
          (hreadout T) (hkernel T) ν S) ∧
        ν.map extendedBase = P.1 ∧
        @MeasurePreserving (ExtendedSpace HermiteSobolev.HDual D) HermiteSobolev.HDual
          (extendedSigma ν) (HermiteSobolev.completedSigma P.1) extendedBase
          (extendedProbability ν) (HermiteSobolev.completedMeasure P.1) ∧
        (∀ r z : ℝ,
          @MeasurePreserving (ExtendedSpace HermiteSobolev.HDual D)
            (ExtendedSpace HermiteSobolev.HDual D) (extendedSigma ν) (extendedSigma ν)
            (extendedTranslation R D r z) (extendedProbability ν) (extendedProbability ν)) ∧
        (∀ T : ℝ, Indep (extendedPastCocycles HermiteSobolev.HDual D T)
          (extendedFutureNoise ν W T) (extendedProbability ν)) ∧
        (∀ (T S : ℝ) (hST : S ≤ T) (lam : DenseSlopeIndex D),
          IdentDistrib (extendedFuturePair Z T lam)
            (fun p : BrownianStartSample HermiteSobolev.HDual =>
              (brownianFutureGreen (Z p.1) T,
                finiteStartIncrements S T hST (U (S, lam) p))) ν (P.1.prod BM)) ∧
        (∀ (T : ℝ) (lam : DenseSlopeIndex D) (z : ℝ),
          MeasurePreserving (futurePairSpatialTranslation T z)
            (ν.map (extendedFuturePair Z T lam)) (ν.map (extendedFuturePair Z T lam))) ∧
        ∀ (T : ℝ) (lam : DenseSlopeIndex D),
          is_spatially_ergodic_future_pair T (ν.map (extendedFuturePair Z T lam))) :
    ∃ (A : Set (ExtendedSpace HermiteSobolev.HDual D))
      (F : ExtendedSpace HermiteSobolev.HDual D → SignedCocycle)
      (H : ExtendedSpace HermiteSobolev.HDual D → ℝ → ℝ → BusemannSign → C(ℝ, ℝ)),
      @MeasurableSet _ (extendedSigma ν) A ∧ extendedProbability ν A = 1 ∧
      @Measurable _ SignedCocycle (extendedSigma ν) signedCocycleSigma F ∧
      (∀ p ∉ A, F p = 0 ∧ H p = 0) ∧
      (∀ t lam : ℝ, ∀ᵐ p ∂extendedProbability ν, ∀ x y : ℝ,
        H p t lam .minus y - H p t lam .minus x =
          H p t lam .plus y - H p t lam .plus x) ∧
      (∀ lam : ℝ, ∀ᵐ p ∂extendedProbability ν, lam ∈ equalSignDomain (F p)) ∧
      (∀ lam : D, ∀ᵐ p ∂extendedProbability ν,
        F p lam.1 .minus = extendedBusemann p lam ∧
        F p lam.1 .plus = extendedBusemann p lam) ∧
      (∀ (t lam : ℝ) (sig : BusemannSign),
        @IdentDistrib (ExtendedSpace HermiteSobolev.HDual D) C(ℝ, ℝ) C(ℝ × ℝ, ℝ)
          (extendedSigma ν) inferInstance inferInstance
          (fun p => signedSpatialIncrements (F p) lam sig t)
          (fun B => brownianSpatialIncrements B lam) (extendedProbability ν) BM) ∧
      ∀ p ∈ A,
        green_positive (Z p.1) ∧
        (∀ (mu : D) (x y z : ℝ × ℝ),
          extendedBusemann p mu (x,y) + extendedBusemann p mu (y,z) =
            extendedBusemann p mu (x,z)) ∧
        (∀ t x y : ℝ, x ≤ y → Monotone (fun mu : D => extendedBusemann p mu ((t,x),(t,y)))) ∧
        (∀ (mu : D) (r t y : ℝ) (hrt : r < t),
          Integrable (signedRecoveryIntegrand (Z p.1) (extendedBusemann p mu) r 0 r t y hrt) ∧
          (∫ w, signedRecoveryIntegrand (Z p.1) (extendedBusemann p mu) r 0 r t y hrt w) =
            Real.exp (extendedBusemann p mu ((r,0),(t,y)))) ∧
        (∀ (mu : D) (r s t x y : ℝ) (hrt : r < t),
          let g := signedRecoveryIntegrand (Z p.1) (extendedBusemann p mu) s x r t y hrt
          Integrable g ∧ 0 < ∫ w, g w ∧
            extendedBusemann p mu ((s,x),(t,y)) = Real.log (∫ w, g w) ∧
            Real.exp (extendedBusemann p mu ((s,x),(t,y))) = ∫ w, g w) ∧
        (∀ t lam sig, H p t lam sig 0 = 0) ∧
        (∀ t lam sig x y, dense_signed_limit D (extendedBusemann p) lam sig ((t,x),(t,y))
          (H p t lam sig y - H p t lam sig x)) ∧
        (∀ t x y mu lam, x ≤ y → mu < lam →
          (H p t mu .minus y - H p t mu .minus x ≤ H p t mu .plus y - H p t mu .plus x) ∧
          (H p t mu .plus y - H p t mu .plus x ≤ H p t lam .minus y - H p t lam .minus x) ∧
          (H p t lam .minus y - H p t lam .minus x ≤ H p t lam .plus y - H p t lam .plus x) ∧
          (H p t mu .plus x - H p t mu .plus y ≤ H p t mu .minus x - H p t mu .minus y) ∧
          (H p t lam .minus x - H p t lam .minus y ≤ H p t mu .plus x - H p t mu .plus y) ∧
          (H p t lam .plus x - H p t lam .plus y ≤ H p t lam .minus x - H p t lam .minus y)) ∧
        (∀ lam sig q, dense_signed_limit D (extendedBusemann p) lam sig q (F p lam sig q)) ∧
        (∀ lam sig x y z, F p lam sig (x,y) + F p lam sig (y,z) = F p lam sig (x,z)) ∧
        (∀ lam sig x, F p lam sig (x,x) = 0) ∧
        (∀ lam sig x y, F p lam sig (x,y) = -F p lam sig (y,x)) ∧
        (∀ lam sig r x y, F p lam sig ((r,x),(r,y)) = H p r lam sig y - H p r lam sig x) ∧
        (∀ lam sig r s t x y (hrs : r < s) (hrt : r < t),
          F p lam sig ((s,x),(t,y)) =
            Real.log (∫ w, GreensCDRP.sheGreen (Z p.1) 1 ⟨(r,w,t,y), hrt⟩ * Real.exp (H p r lam sig w)) -
            Real.log (∫ w, GreensCDRP.sheGreen (Z p.1) 1 ⟨(r,w,s,x), hrs⟩ * Real.exp (H p r lam sig w))) ∧
        (∀ lam sig r s x t y (hrt : r < t),
          let g := signedRecoveryIntegrand (Z p.1) (F p lam sig) s x r t y hrt
          Integrable g ∧ 0 < ∫ w, g w ∧
            Real.exp (F p lam sig ((s,x),(t,y))) = ∫ w, g w ∧
            F p lam sig ((s,x),(t,y)) = Real.log (∫ w, g w)) ∧
        (∀ lam sig s x t y (hst : s < t), is_signed_time_extension (Z p.1) (F p lam sig) s x t y hst) ∧
        (∀ s x t y lam sig,
          Tendsto (fun mu : ℝ => F p mu sig ((s,x),(t,y))) (𝓝[<] lam)
            (𝓝 (F p lam .minus ((s,x),(t,y)))) ∧
          Tendsto (fun mu : ℝ => F p mu sig ((s,x),(t,y))) (𝓝[>] lam)
            (𝓝 (F p lam .plus ((s,x),(t,y))))) ∧
        ∀ lam sig r a s x t y (hrs : r < s) (hrt : r < t),
          let gs := signedRecoveryIntegrand (Z p.1) (F p lam sig) r a r s x hrs
          let gt := signedRecoveryIntegrand (Z p.1) (F p lam sig) r a r t y hrt
          Integrable gs ∧ 0 < ∫ w, gs w ∧ Integrable gt ∧ 0 < ∫ w, gt w ∧
            F p lam sig ((s,x),(t,y)) = Real.log (∫ w, gt w) - Real.log (∫ w, gs w) := by
  classical
  obtain ⟨U, hreadout, hkernel, hU, S, hν, hS, _, hweak, _, hbase, _, _, hpair, _, _⟩ := hconstructed
  let : IsProbabilityMeasure ν := hν
  let : MeasurableSpace (ExtendedSpace HermiteSobolev.HDual D) := extendedSigma ν
  let : IsProbabilityMeasure (extendedProbability ν) :=
    ⟨(Measure.completion_apply ν Set.univ).trans measure_univ⟩
  -- Pull the original common Green positivity through the completed base map.
  have hz0 : ∀ᵐ ω ∂HermiteSobolev.completedMeasure P.1, green_positive (Z ω) := by
    change ∀ᵐ ω ∂P.1.completion, _
    rw [Measure.ae_completion]
    exact cgh_green_positive_ae P.1 W hW Z hZ
  have hz : ∀ᵐ p ∂extendedProbability ν, green_positive (Z p.1) := by
    let : MeasurableSpace HermiteSobolev.HDual := HermiteSobolev.completedSigma P.1
    exact hbase.quasiMeasurePreserving.ae hz0
  let : IsProbabilityMeasure P.1 := P.2.1
  have ha := cesaro_limit_cocycle_completed_ae ι P BM D U hreadout hkernel ν S hS hweak
  have ho := cesaro_limit_slope_order_completed_ae ι P W hW Z hZ BM hBM D U hU hreadout hkernel ν S hS hweak
  have hr := extended_dense_real_recovery_ae P.1 W hW Z hZ BM hBM U hU ν hpair
  -- Intersect the four almost-everywhere assertions before selecting witnesses.
  have hgood : ∀ᵐ p ∂extendedProbability ν,
      green_positive (Z p.1) ∧
      (∀ (mu : D) (x y z : ℝ × ℝ), extendedBusemann p mu (x,y) +
        extendedBusemann p mu (y,z) = extendedBusemann p mu (x,z)) ∧
      (∀ t x y : ℝ, x ≤ y → Monotone (fun mu : D => extendedBusemann p mu ((t,x),(t,y)))) ∧
      (∀ (mu : D) (r t y : ℝ) (hrt : r < t),
        Integrable (signedRecoveryIntegrand (Z p.1) (extendedBusemann p mu) r 0 r t y hrt) ∧
        (∫ w, signedRecoveryIntegrand (Z p.1) (extendedBusemann p mu) r 0 r t y hrt w) =
          Real.exp (extendedBusemann p mu ((r,0),(t,y)))) ∧
      (∀ (mu : D) (r s t x y : ℝ) (hrt : r < t),
        let g := signedRecoveryIntegrand (Z p.1) (extendedBusemann p mu) s x r t y hrt
        Integrable g ∧ 0 < ∫ w, g w ∧
          extendedBusemann p mu ((s,x),(t,y)) = Real.log (∫ w, g w) ∧
          Real.exp (extendedBusemann p mu ((s,x),(t,y))) = ∫ w, g w) := by
    filter_upwards [hz, ha, ho, hr] with p hp hpa hpo hpr
    refine ⟨hp, (fun mu => (hpa mu).1), ?_, ?_, ?_⟩
    · intro t x y hxy a b hab
      exact hpo a b hab t x y hxy
    · intro mu r t y hrt
      exact ⟨(hpr mu r r t 0 y hrt).1, (hpr mu r r t 0 y hrt).2.2.2.symm⟩
    · exact hpr
  obtain ⟨A, hAae, hAm, hAsub⟩ := hgood.exists_measurable_mem
  -- Select the checked deterministic witnesses at every point of the event.
  have hex (p : A) := signed_extension_profiles_and_cocycles D hdense (Z p.1.1)
    (hAsub p.1 p.2).1 (extendedBusemann p.1) (hAsub p.1 p.2).2.1
    (hAsub p.1 p.2).2.2.1 (hAsub p.1 p.2).2.2.2.1
  choose H F hF using hex
  let G : ExtendedSpace HermiteSobolev.HDual D → SignedCocycle := fun p =>
    if hp : p ∈ A then F ⟨p, hp⟩ else 0
  let J : ExtendedSpace HermiteSobolev.HDual D → ℝ → ℝ → BusemannSign → C(ℝ, ℝ) := fun p =>
    if hp : p ∈ A then H ⟨p, hp⟩ else 0
  have hlim : ∀ᵐ p ∂extendedProbability ν, ∀ lam sig q,
      dense_signed_limit D (extendedBusemann p) lam sig q (G p lam sig q) := by
    filter_upwards [hAae] with p hp
    simpa only [G, dite_eq_left hp] using (hF ⟨p, hp⟩).2.2.2.1
  have hmeas := measurable_cesaro_signed_of_dense_limits D hdense ν G hlim
  -- The equal expectations of the two sides give equality at each fixed time.
  have hside (t lam : ℝ) : ∀ᵐ p ∂extendedProbability ν, ∀ x y : ℝ,
      J p t lam .minus y - J p t lam .minus x = J p t lam .plus y - J p t lam .plus x := by
    apply extended_signed_spatial_sides_ae_eq ι P W hW Z hZ BM hBM D hdense U hU ν hpair
      t lam (fun p => J p t lam .minus) (fun p => J p t lam .plus)
    · filter_upwards [hAae] with p hp
      simpa only [J, dite_eq_left hp] using (hF ⟨p, hp⟩).2.1 t lam .minus
    · filter_upwards [hAae] with p hp
      simpa only [J, dite_eq_left hp] using (hF ⟨p, hp⟩).2.1 t lam .plus
    · filter_upwards [ho] with p hp
      exact fun a b hab x y hxy => hp a b hab t x y hxy
    · filter_upwards [ha] with p hp
      exact fun a x y => (hp a).2.2 (t,x) (t,y)
  -- Countable rational cuts make the equality simultaneous for all endpoints.
  have hsign (lam : ℝ) : ∀ᵐ p ∂extendedProbability ν, lam ∈ equalSignDomain (G p) := by
    have hrat : ∀ᵐ p ∂extendedProbability ν, ∀ q : ℚ, ∀ x y : ℝ,
        J p q lam .minus y - J p q lam .minus x =
          J p q lam .plus y - J p q lam .plus x :=
      ae_all_iff.mpr (fun q : ℚ => hside q lam)
    filter_upwards [hAae, hrat] with p hp hq
    change G p lam .minus = G p lam .plus
    ext ⟨⟨s, x⟩, ⟨t, y⟩⟩
    obtain ⟨q, hqst⟩ := exists_rat_lt (min s t)
    have hqs : (q : ℝ) < s := lt_of_lt_of_le hqst (min_le_left _ _)
    have hqt : (q : ℝ) < t := lt_of_lt_of_le hqst (min_le_right _ _)
    have heq : J p q lam .minus = J p q lam .plus := by
      ext w
      have h := hq q 0 w
      have hpin := (hF ⟨p, hp⟩).1
      simp only [J, dite_eq_left hp] at h ⊢
      rw [hpin q lam .minus, hpin q lam .plus, sub_zero, sub_zero] at h
      exact h
    have href := (hF ⟨p, hp⟩).2.2.2.2.2.2.2.2.1
    simp only [G, dite_eq_left hp]
    rw [href lam .minus q s t x y hqs hqt, href lam .plus q s t x y hqs hqt]
    simp only [J, dite_eq_left hp] at heq
    rw [heq]
  -- Dense slopes are squeezed between the two side profiles at rational cuts.
  have hdenseeq (a : D) : ∀ᵐ p ∂extendedProbability ν,
      G p a.1 .minus = extendedBusemann p a ∧ G p a.1 .plus = extendedBusemann p a := by
    obtain ⟨u, _, hu⟩ := dense_signed_slope_sequence D hdense a .minus
    obtain ⟨v, _, hv⟩ := dense_signed_slope_sequence D hdense a .plus
    have hul : ∀ᶠ n in atTop, (u n : ℝ) ≤ a := by
      filter_upwards [(tendsto_nhdsWithin_iff.mp (tendsto_comap_iff.mp hu.2)).2] with n hn
      exact le_of_lt hn
    have hvr : ∀ᶠ n in atTop, (a : ℝ) ≤ v n := by
      filter_upwards [(tendsto_nhdsWithin_iff.mp (tendsto_comap_iff.mp hv.2)).2] with n hn
      exact le_of_lt hn
    have hrat : ∀ᵐ p ∂extendedProbability ν, ∀ q : ℚ, ∀ x y : ℝ,
        J p q a.1 .minus y - J p q a.1 .minus x =
          J p q a.1 .plus y - J p q a.1 .plus x :=
      ae_all_iff.mpr (fun q : ℚ => hside q a.1)
    filter_upwards [hAae, hrat, ha] with p hp heq hadd
    have hg := hAsub p hp
    have hf := hF ⟨p, hp⟩
    have hsp (q : ℚ) (x y : ℝ) :
        extendedBusemann p a ((q,x),(q,y)) = J p q a.1 .minus y - J p q a.1 .minus x := by
      have hforward (x y : ℝ) (hxy : x ≤ y) :
          extendedBusemann p a ((q,x),(q,y)) = J p q a.1 .minus y - J p q a.1 .minus x := by
        have hl := (hf.2.1 q a.1 .minus x y).comp hu.2
        have hr := (hf.2.1 q a.1 .plus x y).comp hv.2
        have hlo := le_of_tendsto hl (hul.mono fun n hn => hg.2.2.1 q x y hxy hn)
        have hhi := le_of_tendsto_of_tendsto tendsto_const_nhds hr
          (hvr.mono fun n hn => hg.2.2.1 q x y hxy hn)
        have hs := heq q x y
        simp only [J, dite_eq_left hp] at hs ⊢
        linarith only [hlo, hhi, hs]
      rcases le_total x y with hxy | hyx
      · exact hforward x y hxy
      · rw [(hadd a).2.2 (q,x) (q,y), hforward y x hyx]
        ring
    have hanchor (q : ℚ) (w : ℝ) :
        extendedBusemann p a ((q,0),(q,w)) = H ⟨p, hp⟩ q a.1 .minus w := by
      have h := hsp q 0 w
      simp only [J, dite_eq_left hp, hf.1, sub_zero] at h
      exact h
    have hminus : G p a.1 .minus = extendedBusemann p a := by
      ext ⟨⟨s,x⟩,⟨t,y⟩⟩
      obtain ⟨q, hqst⟩ := exists_rat_lt (min s t)
      have hqs : (q : ℝ) < s := lt_of_lt_of_le hqst (min_le_left _ _)
      have hqt : (q : ℝ) < t := lt_of_lt_of_le hqst (min_le_right _ _)
      have hs := (hg.2.2.2.2 a q q s 0 x hqs).2.2.1
      have ht := (hg.2.2.2.2 a q q t 0 y hqt).2.2.1
      have href := hf.2.2.2.2.2.2.2.2.1 a.1 .minus q s t x y hqs hqt
      have hfactor (w : ℝ) : extendedBusemann p a ((q,0),(q,w)) =
          H ⟨p, hp⟩ q a.1 .minus w := hanchor q w
      simp only [signedRecoveryIntegrand, hfactor] at hs ht
      have hadd' := (hadd a).1 (q,0) (s,x) (t,y)
      simp only [G, dite_eq_left hp]
      rw [href, ← ht, ← hs]
      linarith only [hadd']
    have hplus : G p a.1 .plus = extendedBusemann p a := by
      have he : G p a.1 .minus = G p a.1 .plus := by
        have hrat' := heq
        ext ⟨⟨s,x⟩,⟨t,y⟩⟩
        obtain ⟨q, hqst⟩ := exists_rat_lt (min s t)
        have hqs : (q : ℝ) < s := lt_of_lt_of_le hqst (min_le_left _ _)
        have hqt : (q : ℝ) < t := lt_of_lt_of_le hqst (min_le_right _ _)
        have hprof : H ⟨p, hp⟩ q a.1 .minus = H ⟨p, hp⟩ q a.1 .plus := by
          ext w
          have hh := hrat' q 0 w
          simp only [J, dite_eq_left hp, hf.1, sub_zero] at hh
          exact hh
        simp only [G, dite_eq_left hp]
        rw [hf.2.2.2.2.2.2.2.2.1 a.1 .minus q s t x y hqs hqt,
          hf.2.2.2.2.2.2.2.2.1 a.1 .plus q s t x y hqs hqt, hprof]
      exact he.symm.trans hminus
    exact ⟨hminus, hplus⟩
  -- The arbitrary-tilt enlargement law uses the same two chosen profiles.
  have hlaw (t lam : ℝ) (sig : BusemannSign) :
      @IdentDistrib (ExtendedSpace HermiteSobolev.HDual D) C(ℝ, ℝ) C(ℝ × ℝ, ℝ)
        (extendedSigma ν) inferInstance inferInstance
        (fun p => signedSpatialIncrements (G p) lam sig t)
        (fun B => brownianSpatialIncrements B lam) (extendedProbability ν) BM := by
    have hprofC : ∀ᵐ p ∂extendedProbability ν, ∀ x y : ℝ,
        dense_signed_limit D (extendedBusemann p) lam .minus ((t,x),(t,y))
          (J p t lam .minus y - J p t lam .minus x) ∧
        dense_signed_limit D (extendedBusemann p) lam .plus ((t,x),(t,y))
          (J p t lam .plus y - J p t lam .plus x) ∧
        J p t lam .minus y - J p t lam .minus x = J p t lam .plus y - J p t lam .plus x := by
      filter_upwards [hAae, hside t lam] with p hp hsame
      intro x y
      simp only [J, dite_eq_left hp]
      exact ⟨(hF ⟨p, hp⟩).2.1 t lam .minus x y,
        (hF ⟨p, hp⟩).2.1 t lam .plus x y, by simpa only [J, dite_eq_left hp] using hsame x y⟩
    have hprof : ∀ᵐ p ∂ν, ∀ x y : ℝ,
        dense_signed_limit D (extendedBusemann p) lam .minus ((t,x),(t,y))
          (J p t lam .minus y - J p t lam .minus x) ∧
        dense_signed_limit D (extendedBusemann p) lam .plus ((t,x),(t,y))
          (J p t lam .plus y - J p t lam .plus x) ∧
        J p t lam .minus y - J p t lam .minus x = J p t lam .plus y - J p t lam .plus x := by
      rw [← Measure.ae_completion ν]
      exact hprofC
    have heq : (fun p => signedSpatialIncrements (G p) lam sig t) =ᵐ[extendedProbability ν]
        (fun p => (⟨fun q => J p t lam sig q.2 - J p t lam sig q.1, by fun_prop⟩ : C(ℝ × ℝ, ℝ))) := by
      filter_upwards [hAae] with p hp
      ext q
      simpa only [signedSpatialIncrements, G, J, dite_eq_left hp, ContinuousMap.coe_mk] using
        (hF ⟨p, hp⟩).2.2.2.2.2.2.2.1 lam sig t q.1 q.2
    have hleft := cesaro_signed_arbitrary_tilt_spatial_law ι P W hW Z hZ BM hBM D
      (Set.to_countable D) hdense lam t U hU (hreadout t) (hkernel t) ν S hS (hweak t)
      (fun p => J p t lam .minus) (fun p => J p t lam .plus) hprof
    have hright := cesaro_signed_arbitrary_tilt_spatial_law_right ι P W hW Z hZ BM hBM D
      (Set.to_countable D) hdense lam t U hU (hreadout t) (hkernel t) ν S hS (hweak t)
      (fun p => J p t lam .minus) (fun p => J p t lam .plus) hprof
    cases sig with
    | minus => exact (IdentDistrib.of_ae_eq hleft.aemeasurable_fst heq.symm).symm.trans hleft
    | plus => exact (IdentDistrib.of_ae_eq hright.aemeasurable_fst heq.symm).symm.trans hright
  refine ⟨A, G, J, hAm, (mem_ae_iff_prob_eq_one hAm).mp hAae, hmeas, ?_, hside, hsign, hdenseeq, hlaw, ?_⟩
  · intro p hp
    simp only [G, J, dite_eq_right hp, and_self]
  · intro p hp
    have hg := hAsub p hp
    have hf := hF ⟨p, hp⟩
    -- Anchored Green recovery transfers the profile limits to real slopes.
    have hreal (s x t y lam : ℝ) (sig : BusemannSign) :=
      signed_real_slope_limits_of_anchored_recovery D hdense (extendedBusemann p)
        hg.2.2.1 hg.2.1 (H ⟨p, hp⟩) hf.1 hf.2.1
        (fun t x y mu lam hxy hml => ⟨(hf.2.2.1 t x y mu lam hxy hml).1,
          (hf.2.2.1 t x y mu lam hxy hml).2.1,
          (hf.2.2.1 t x y mu lam hxy hml).2.2.1⟩)
        (Z p.1) (fun r t y hrt w => by
          change 0 ≤ GreensCDRP.heat (t-r) (y-w) * (Z p.1) (⟨(r,w,t,y), hrt.le⟩, 1)
          exact (mul_pos (GreensCDRP.HeatKernel.heat_pos (sub_pos.mpr hrt) _) (hg.1 _)).le)
        (fun mu sig r t y hrt => by
          have h := dense_signed_anchored_green_limit D hdense (Z p.1) hg.1 (extendedBusemann p)
            hg.2.1 hg.2.2.1 hg.2.2.2.1 r t y mu hrt sig (H ⟨p, hp⟩ r mu sig)
            (hf.1 r mu sig) (hf.2.1 r mu sig 0)
          exact ⟨h.1, h.2.1⟩)
        (fun q r t y hrt => hg.2.2.2.1 q r t y hrt |>.1)
        (F ⟨p, hp⟩) (fun mu sig r s x t y hrs hrt =>
          hf.2.2.2.2.2.2.2.2.1 mu sig r s t x y hrs hrt) s x t y lam sig
    simp only [G, J, dite_eq_left hp]
    exact ⟨hg.1, hg.2.1, hg.2.2.1, hg.2.2.2.1, hg.2.2.2.2, hf.1, hf.2.1,
      hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2.1,
      hf.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.2.1,
      hf.2.2.2.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.2.2.2.1,
      hreal, hf.2.2.2.2.2.2.2.2.2.2.2⟩


/-- The CDRP signed Busemann extension in `Bproc2`, `foofifoo`, `b:def2`,
`NEBus2hat`, and `b-=b+` has its joint pathwise and marginal properties. -/
theorem exists_signed_busemann_extension_provider
    (ι : HermiteSobolev.Inclusion) (V : HermiteSobolev.L2Actions)
    (R : HermiteSobolev.TestActions ι V) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (_hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (D : Set ℝ) [Countable D] (hdense : Dense D)
    (ν : Measure (ExtendedSpace HermiteSobolev.HDual D))
    (hconstructed :
    ∃ (U : BrownianStartFamily HermiteSobolev.HDual)
      (hreadout : ∀ (T : ℝ) (Q : Set.Iic T),
        AEMeasurable (finiteStartLawReadout D T U Q) (P.1.prod BM))
      (hkernel : ∀ T : ℝ,
        Measurable (fun Q => finiteStartLaw P.1 BM D T U Q (hreadout T Q))),
      (∀ S lam : ℝ, ∀ᵐ p ∂P.1.prod BM,
        is_brownian_start_solution (Z p.1) p.2 lam S (U (S, lam) p)) ∧
      ∃ (S : ℕ → ℝ),
        IsProbabilityMeasure ν ∧ Tendsto S atTop atBot ∧
        (∀ (T : ℝ) (Q : Set.Iio T),
          IsProbabilityMeasure (finiteStartCesaroLaw P.1 BM D T U
            (hreadout T) (hkernel T) Q)) ∧
        (∀ T : ℝ, cesaro_weak_convergence P.1 BM D T U
          (hreadout T) (hkernel T) ν S) ∧
        ν.map extendedBase = P.1 ∧
        @MeasurePreserving (ExtendedSpace HermiteSobolev.HDual D) HermiteSobolev.HDual
          (extendedSigma ν) (HermiteSobolev.completedSigma P.1) extendedBase
          (extendedProbability ν) (HermiteSobolev.completedMeasure P.1) ∧
        (∀ r z : ℝ,
          @MeasurePreserving (ExtendedSpace HermiteSobolev.HDual D)
            (ExtendedSpace HermiteSobolev.HDual D) (extendedSigma ν) (extendedSigma ν)
            (extendedTranslation R D r z) (extendedProbability ν) (extendedProbability ν)) ∧
        (∀ T : ℝ, Indep (extendedPastCocycles HermiteSobolev.HDual D T)
          (extendedFutureNoise ν W T) (extendedProbability ν)) ∧
        (∀ (T S : ℝ) (hST : S ≤ T) (lam : DenseSlopeIndex D),
          IdentDistrib (extendedFuturePair Z T lam)
            (fun p : BrownianStartSample HermiteSobolev.HDual =>
              (brownianFutureGreen (Z p.1) T,
                finiteStartIncrements S T hST (U (S, lam) p))) ν (P.1.prod BM)) ∧
        (∀ (T : ℝ) (lam : DenseSlopeIndex D) (z : ℝ),
          MeasurePreserving (futurePairSpatialTranslation T z)
            (ν.map (extendedFuturePair Z T lam)) (ν.map (extendedFuturePair Z T lam))) ∧
        ∀ (T : ℝ) (lam : DenseSlopeIndex D),
          is_spatially_ergodic_future_pair T (ν.map (extendedFuturePair Z T lam))) :
    ∃ F : ExtendedSpace HermiteSobolev.HDual D → SignedCocycle,
      @Measurable (ExtendedSpace HermiteSobolev.HDual D) SignedCocycle
        (extendedSigma ν) signedCocycleSigma F ∧
      (∀ lam : ℝ, ∀ᵐ p ∂extendedProbability ν, lam ∈ equalSignDomain (F p)) ∧
      (∀ (t lam : ℝ) (sig : BusemannSign),
        @IdentDistrib (ExtendedSpace HermiteSobolev.HDual D) C(ℝ, ℝ) C(ℝ × ℝ, ℝ)
          (extendedSigma ν) inferInstance inferInstance
          (fun p => signedSpatialIncrements (F p) lam sig t)
          (fun B => brownianSpatialIncrements B lam) (extendedProbability ν) BM) ∧
      (∃ A : Set (ExtendedSpace HermiteSobolev.HDual D),
        @MeasurableSet (ExtendedSpace HermiteSobolev.HDual D) (extendedSigma ν) A ∧
        extendedProbability ν A = 1 ∧ ∀ p ∈ A,

        (∀ (lam : ℝ) (sig : BusemannSign) (s x t y : ℝ),
          dense_signed_limit D (extendedBusemann p) lam sig ((s,x),(t,y))
            (F p lam sig ((s,x),(t,y)))) ∧

        (∀ (lam : ℝ) (sig : BusemannSign) (t x : ℝ),
          F p lam sig ((t,x),(t,x)) = 0) ∧
        (∀ (lam : ℝ) (sig : BusemannSign) (t x y : ℝ),
          F p lam sig ((t,x),(t,y)) = -F p lam sig ((t,y),(t,x))) ∧

        (∀ (lam : ℝ) (sig : BusemannSign) (s x t y : ℝ) (hst : s < t),
          is_signed_time_extension (Z p.1) (F p lam sig) s x t y hst) ∧
        (∀ (lam : ℝ) (sig : BusemannSign) (s x t y : ℝ), t < s →
          F p lam sig ((s,x),(t,y)) = -F p lam sig ((t,y),(s,x))) ∧

        (∀ (lam : ℝ) (sig : BusemannSign) (r a s x t y : ℝ)
            (hrs : r < s) (hrt : r < t),
          let gs := signedRecoveryIntegrand (Z p.1) (F p lam sig) r a r s x hrs
          let gt := signedRecoveryIntegrand (Z p.1) (F p lam sig) r a r t y hrt
          Integrable gs ∧ 0 < ∫ w, gs w ∧
          Integrable gt ∧ 0 < ∫ w, gt w ∧
          F p lam sig ((s,x),(t,y)) = Real.log (∫ w, gt w) - Real.log (∫ w, gs w)) ∧

        (∀ t x y mu lam : ℝ, x < y → mu < lam →
          F p mu .minus ((t,x),(t,y)) ≤ F p mu .plus ((t,x),(t,y)) ∧
          F p mu .plus ((t,x),(t,y)) ≤ F p lam .minus ((t,x),(t,y)) ∧
          F p lam .minus ((t,x),(t,y)) ≤ F p lam .plus ((t,x),(t,y)) ∧
          F p mu .plus ((t,y),(t,x)) ≤ F p mu .minus ((t,y),(t,x)) ∧
          F p lam .minus ((t,y),(t,x)) ≤ F p mu .plus ((t,y),(t,x)) ∧
          F p lam .plus ((t,y),(t,x)) ≤ F p lam .minus ((t,y),(t,x))) ∧

        (∀ (lam : ℝ) (sig : BusemannSign) (r s t x y z : ℝ),
          F p lam sig ((r,x),(s,y)) + F p lam sig ((s,y),(t,z)) =
            F p lam sig ((r,x),(t,z))) ∧

        (∀ (s x t y lam : ℝ) (sig : BusemannSign),
          Tendsto (fun mu : ℝ => F p mu sig ((s,x),(t,y))) (𝓝[<] lam)
            (𝓝 (F p lam .minus ((s,x),(t,y)))) ∧
          Tendsto (fun mu : ℝ => F p mu sig ((s,x),(t,y))) (𝓝[>] lam)
            (𝓝 (F p lam .plus ((s,x),(t,y))))) ∧

        ∀ (lam : ℝ) (sig : BusemannSign) (r s x t y : ℝ) (hrt : r < t),
          let g := signedRecoveryIntegrand (Z p.1) (F p lam sig) s x r t y hrt
          Integrable g ∧ 0 < ∫ w, g w ∧
          Real.exp (F p lam sig ((s,x),(t,y))) = ∫ w, g w) ∧

      ∀ lam : DenseSlopeIndex D, ∀ᵐ p ∂extendedProbability ν,
        F p lam.1 .minus = extendedBusemann p lam ∧
        F p lam.1 .plus = extendedBusemann p lam :=
by
  -- Retain the recall hypothesis in the interface while consuming the supplied constructed law.
  classical
  -- Use the single completed-law event and its selected signed profiles.
  obtain ⟨A, F, H, hAm, hA1, hmeas, _, _, hsign, hdenseeq, hlaw, hpaths⟩ :=
    signed_extension_common_event ι V R P W hW Z hZ BM hBM D hdense ν hconstructed
  refine ⟨F, hmeas, hsign, hlaw, ⟨A, hAm, hA1, ?_⟩, hdenseeq⟩
  intro p hp
  obtain ⟨_, _, _, _, _, _, _, hord, hlim, hadd, hdiag, hrev, hsp, _, hfull,
    htime, hreal, hratio⟩ := hpaths p hp
  -- Translate profile increment order into order of the same cocycles.
  refine ⟨?_, ?_, ?_, htime, ?_, hratio, ?_, ?_, hreal, ?_⟩
  · intro lam sig s x t y
    exact hlim lam sig ((s,x),(t,y))
  · intro lam sig t x
    exact hdiag lam sig (t,x)
  · intro lam sig t x y
    exact hrev lam sig (t,x) (t,y)
  · intro lam sig s x t y _
    exact hrev lam sig (s,x) (t,y)
  · intro t x y mu lam hxy hml
    simpa only [hsp] using hord t x y mu lam hxy.le hml
  · intro lam sig r s t x y z
    exact hadd lam sig (r,x) (s,y) (t,z)
  · intro lam sig r s x t y hrt
    exact ⟨(hfull lam sig r s x t y hrt).1,
      (hfull lam sig r s x t y hrt).2.1,
      (hfull lam sig r s x t y hrt).2.2.1⟩

end KPZErgodicity

end
