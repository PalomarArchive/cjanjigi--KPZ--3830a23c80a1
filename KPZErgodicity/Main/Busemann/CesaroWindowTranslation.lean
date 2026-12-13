module

public import KPZErgodicity.Main.Green.StationarySpatialShift
public import KPZErgodicity.Main.Busemann.ExtendedSpace
public import KPZErgodicity.Main.Busemann.CesaroCutoffComparison
public import KPZErgodicity.Frozen.Main.ExtendedLaw.ExtendedTranslation

@[expose] public section

/-! Time and space translations of finite-start windows. -/

open MeasureTheory ProbabilityTheory Filter

namespace KPZErgodicity

/-- The window action induced by `extendedTranslation` shifts both endpoints. -/
noncomputable def finiteStartWindowTranslation
    {ι : HermiteSobolev.Inclusion} {U : HermiteSobolev.L2Actions}
    (R : HermiteSobolev.TestActions ι U) (D : Set ℝ) (T r z : ℝ)
    (p : FiniteStartLawSpace HermiteSobolev.HDual D (T + r)) :
    FiniteStartLawSpace HermiteSobolev.HDual D T :=
  (HermiteSobolev.dualSymmetry R (.shift r z) p.1,
    fun lam => ⟨fun q => p.2 lam
      ((⟨r + q.1.1.1, by change T + r ≤ r + q.1.1.1; simpa only [add_comm] using add_le_add_left q.1.1.2 r⟩, z + q.1.2),
       (⟨r + q.2.1.1, by change T + r ≤ r + q.2.1.1; simpa only [add_comm] using add_le_add_left q.2.1.2 r⟩, z + q.2.2)),
      (p.2 lam).continuous.comp (by fun_prop)⟩)

/-- `extendedTranslation` commutes with restriction to the translated window. -/
theorem extendedFutureRestriction_translation
    {ι : HermiteSobolev.Inclusion} {U : HermiteSobolev.L2Actions}
    (R : HermiteSobolev.TestActions ι U) (D : Set ℝ) (T r z : ℝ)
    (p : ExtendedSpace HermiteSobolev.HDual D) :
    finiteStartWindowTranslation R D T r z (extendedFutureRestriction D (T + r) p) =
      extendedFutureRestriction D T (extendedTranslation R D r z p) := by
  -- Both sides have the literal shifted base and evaluate the same endpoints.
  rfl

/-- The time-space product action preserves the canonical noise and Brownian laws,
by `stationary_spatial_shift_measurePreserving` and the same automorphism law. -/
theorem stationary_shift_measurePreserving
    (ι : HermiteSobolev.Inclusion) (U : HermiteSobolev.L2Actions)
    (R : HermiteSobolev.TestActions ι U) (P : HermiteSobolev.CanonicalMeasure ι)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (r z : ℝ) :
    MeasurePreserving
      (fun p : HermiteSobolev.HDual × C(ℝ, ℝ) =>
        (HermiteSobolev.dualSymmetry R (.shift r z) p.1, PathLaws.reanchorPath z p.2))
      (P.1.prod BM) (P.1.prod BM) := by
  let : IsProbabilityMeasure P.1 := P.property.1
  -- Preserve the noise by the canonical automorphism and the path by reanchoring.
  obtain ⟨G, hG, _⟩ := HermiteSobolev.TestActions.exists_unique_dualAutomorphisms ι U R
  have hcoe : (G (.shift r z) : HermiteSobolev.HDual → HermiteSobolev.HDual) =
      HermiteSobolev.dualSymmetry R (.shift r z) :=
    congrArg (fun T : HermiteSobolev.HDual →L[ℝ] HermiteSobolev.HDual =>
      (T : HermiteSobolev.HDual → HermiteSobolev.HDual)) (hG _)
  have hn : MeasurePreserving (HermiteSobolev.dualSymmetry R (.shift r z)) P.1 P.1 := by
    have hp := HermiteSobolev.generated_dual_group_measurePreserving
      ι U R P G hG _ (Subgroup.subset_closure ⟨.shift r z, rfl⟩)
    change MeasurePreserving (G (.shift r z) : HermiteSobolev.HDual → HermiteSobolev.HDual) P.1 P.1 at hp
    rwa [hcoe] at hp
  have hb := (PathLaws.isTwoSidedBrownianReal_iff_drift_one_zero_provider BM (fun B => B)).mpr hBM
  have hr : MeasurePreserving (PathLaws.reanchorPath z) BM BM := by
    refine ⟨(PathLaws.continuous_reanchorPath_provider z).measurable, ?_⟩
    have hmap := (hb.reanchor_provider z).2.map_eq
    change BM.map (PathLaws.reanchorPath z) = BM.map id at hmap
    simpa only [Measure.map_id] using hmap
  exact hn.prod hr

/-- The physical Green function transforms by `stationary_spatial_shift_green_ae`'s
inverse-noise shift argument with both time and space parameters. -/
theorem stationary_shift_green_ae
    (ι : HermiteSobolev.Inclusion) (U : HermiteSobolev.L2Actions)
    (R : HermiteSobolev.TestActions ι U) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z) (r z : ℝ) :
    ∀ᵐ ω ∂P.1, ∀ (s y t x : ℝ) (h : s < t),
      GreensCDRP.greenFunction (Z (HermiteSobolev.dualSymmetry R (.shift r z) ω))
        1 s y t x h = GreensCDRP.greenFunction (Z ω) 1 (s + r) (y + z)
          (t + r) (x + z) (by linarith) := by
  let : IsProbabilityMeasure P.1 := P.property.1
  obtain ⟨G, hG, _⟩ := HermiteSobolev.TestActions.exists_unique_dualAutomorphisms ι U R
  have hcoe (q : HermiteSobolev.Symmetry) :
      (G q : HermiteSobolev.HDual → HermiteSobolev.HDual) =
        HermiteSobolev.dualSymmetry R q :=
    congrArg (fun T : HermiteSobolev.HDual →L[ℝ] HermiteSobolev.HDual =>
      (T : HermiteSobolev.HDual → HermiteSobolev.HDual)) (hG q)
  have hmp : MeasurePreserving (HermiteSobolev.dualSymmetry R (.shift r z)) P.1 P.1 := by
    have hp := HermiteSobolev.generated_dual_group_measurePreserving
      ι U R P G hG _ (Subgroup.subset_closure ⟨.shift r z, rfl⟩)
    change MeasurePreserving (G (.shift r z) : HermiteSobolev.HDual → HermiteSobolev.HDual) P.1 P.1 at hp
    rwa [hcoe] at hp
  have hnoise (f g : HermiteSobolev.L2)
      (hg : (g : ℝ × ℝ → ℝ) =ᵐ[volume] GreensCDRP.shiftFun (-r) (-z) f) :
      (fun ω => W f (HermiteSobolev.dualSymmetry R (.shift r z) ω)) =ᵐ[P.1] W g := by
    -- The dual action moves the noise test by the inverse time-space shift.
    have heq : U.1 (.shift (-r) (-z)) f = g :=
      Lp.ext ((U.property (.shift (-r) (-z)) f).trans hg.symm)
    filter_upwards [HermiteSobolev.white_noise_symmetry
      ι U R P W hW hrecall G hG (.shift r z) f] with ω hω
    change W f ((G (.shift r z) : HermiteSobolev.HDual → HermiteSobolev.HDual) ω) = _ at hω
    rw [hcoe] at hω
    simpa only [HermiteSobolev.inverseSymmetry, heq] using hω
  have hcov := GreensCDRP.greenFunction_and_normalizedGreen_shift_covariance
    HermiteSobolev.HDual P.1 W hW Z hZ (-r) (-z)
    (HermiteSobolev.dualSymmetry R (.shift r z)) hmp hnoise
  -- Translate both physical endpoints forward after applying Green covariance.
  filter_upwards [hcov] with ω hω
  intro s y t x h
  have hg := hω.2 (s + r) (y + z) (t + r) (x + z) 1 (by linarith)
  simpa only [add_neg_cancel_right, GreensCDRP.greenFunction,
    GreensCDRP.normalizedGreen] using hg

/-- Brownian-start log heights transform under `stationary_shift_green_ae` and
`stationary_shift_measurePreserving`, for the same physical solutions. The
accepted `brownianStartValue_solution` certificate supplies the integral and
initial-profile formulas used in the two cases. -/
theorem stationary_shift_log_ae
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
    (V : BrownianStartFamily HermiteSobolev.HDual)
    (hV : ∀ S lam : ℝ, ∀ᵐ p ∂P.1.prod BM,
      is_brownian_start_solution (Z p.1) p.2 lam S (V (S, lam) p))
    (S lam r z : ℝ) :
    ∀ᵐ p ∂P.1.prod BM, ∀ (t : Set.Ici S) (x : ℝ),
      Real.log (brownianStartValue S
        (V (S, lam) (HermiteSobolev.dualSymmetry R (.shift r z) p.1,
          PathLaws.reanchorPath z p.2)) t t.2 x) =
      Real.log (brownianStartValue (S + r) (V (S + r, lam) p) (t + r)
        (by simpa only [add_comm] using add_le_add_left t.2 r) (x + z)) - (p.2 z + lam * z) := by
  let : IsProbabilityMeasure P.1 := P.property.1
  let θ := fun p : BrownianStartSample HermiteSobolev.HDual =>
    (HermiteSobolev.dualSymmetry R (.shift r z) p.1, PathLaws.reanchorPath z p.2)
  have hmp : MeasurePreserving θ (P.1.prod BM) (P.1.prod BM) :=
    stationary_shift_measurePreserving ι U R P BM hBM r z
  -- Transfer both solution certificates and Green covariance to one full event.
  have hg := (Measure.quasiMeasurePreserving_fst (μ := P.1) (ν := BM)).ae
    (stationary_shift_green_ae ι U R P W hW hrecall Z hZ r z)
  filter_upwards [hg, hV (S + r) lam, hmp.quasiMeasurePreserving.ae (hV S lam)]
    with p hp hv hvθ
  intro t x
  by_cases ht : (t : ℝ) = S
  · -- At the start compare the exponential initial profiles.
    have h0 : t = ⟨S, le_rfl⟩ := Subtype.ext ht
    subst t
    have ha : brownianStartValue S (V (S, lam) (θ p)) S le_rfl x =
        (brownianTiltFamily (θ p).2 lam).1 x := by
      simpa only [brownianStartValue, sub_self] using hvθ.1 x
    have hb : brownianStartValue (S + r) (V (S + r, lam) p) (S + r) le_rfl (x + z) =
        (brownianTiltFamily p.2 lam).1 (x + z) := by
      simpa only [brownianStartValue, sub_self] using hv.1 (x + z)
    rw [ha, hb]
    simp only [brownianTiltFamily, KPZInvariance.initialProfile, Real.log_exp,
      PathLaws.reanchorPath, ContinuousMap.coe_mk, θ]
    ring
  · -- For positive elapsed time translate the guarded solution integral.
    have hpos : S < (t : ℝ) := lt_of_le_of_ne t.2 (Ne.symm ht)
    have hpos' : S + r < (t : ℝ) + r := by simpa only [add_comm] using add_lt_add_left hpos r
    have ha := (brownianStartValue_solution (Z (θ p).1) (θ p).2 lam S
      (V (S, lam) (θ p)) hvθ t hpos x).2.2.2.2.2.2
    have hb := (brownianStartValue_solution (Z p.1) p.2 lam (S + r)
      (V (S + r, lam) p) hv ((t : ℝ) + r) hpos' (x + z)).2.2.2.2.2.2
    have hi : brownianStartValue S (V (S, lam) (θ p)) t t.2 x =
        Real.exp (-(p.2 z + lam * z)) *
          brownianStartValue (S + r) (V (S + r, lam) p) ((t : ℝ) + r)
            hpos'.le (x + z) := by
      -- Reanchoring extracts one factor, and volume is translation invariant.
      rw [ha, hb, ← MeasureTheory.integral_const_mul]
      calc
        _ = ∫ y : ℝ, (Real.exp (-(p.2 z + lam * z)) *
            (GreensCDRP.greenFunction (Z p.1) 1 (S + r) (y + z)
              ((t : ℝ) + r) (x + z) hpos' *
              Real.exp (p.2 (y + z) + lam * (y + z)))) := by
          apply integral_congr_ae
          filter_upwards [] with y
          rw [hp S y t x hpos]
          simp only [brownianTiltFamily, KPZInvariance.initialProfile, θ,
            PathLaws.reanchorPath, ContinuousMap.coe_mk]
          have he : Real.exp (p.2 (y + z) - p.2 z + lam * y) =
              Real.exp (-(p.2 z + lam * z)) * Real.exp (p.2 (y + z) + lam * (y + z)) := by
            rw [← Real.exp_add]
            congr 1; ring
          rw [he]
          ring
        _ = _ := by
          simpa only [brownianTiltFamily, KPZInvariance.initialProfile, ContinuousMap.coe_mk] using
            (integral_add_right_eq_self (μ := volume) (fun y : ℝ =>
              Real.exp (-(p.2 z + lam * z)) *
                (GreensCDRP.greenFunction (Z p.1) 1 (S + r) y ((t : ℝ) + r)
                  (x + z) hpos' * Real.exp (p.2 y + lam * y))) z)
    have hvpos : 0 < brownianStartValue (S + r) (V (S + r, lam) p)
        ((t : ℝ) + r) hpos'.le (x + z) := (V (S + r, lam) p).2 _
    -- Positivity allows taking logarithms of the common factor.
    rw [hi, Real.log_mul (Real.exp_ne_zero _) (ne_of_gt hvpos), Real.log_exp]
    ring

/-- The window action is continuous. Its base action uses the accepted
`TestActions.exists_unique_dualAutomorphisms`, and each slope uses the accepted
`ContinuousMap.continuous_precomp`. -/
theorem continuous_finiteStartWindowTranslation
    {ι : HermiteSobolev.Inclusion} {U : HermiteSobolev.L2Actions}
    (R : HermiteSobolev.TestActions ι U) (D : Set ℝ) (T r z : ℝ) :
    Continuous (finiteStartWindowTranslation R D T r z) := by
  -- The path action is precomposition by the continuous endpoint translation.
  let i : C((Set.Ici T × ℝ) × (Set.Ici T × ℝ),
      (Set.Ici (T + r) × ℝ) × (Set.Ici (T + r) × ℝ)) :=
    ⟨fun q => ((⟨r + q.1.1.1, by
      change T + r ≤ r + q.1.1.1
      simpa only [add_comm] using add_le_add_left q.1.1.2 r⟩, z + q.1.2),
      (⟨r + q.2.1.1, by
      change T + r ≤ r + q.2.1.1
      simpa only [add_comm] using add_le_add_left q.2.1.2 r⟩, z + q.2.2)), by fun_prop⟩
  obtain ⟨G, hG, _⟩ := HermiteSobolev.TestActions.exists_unique_dualAutomorphisms ι U R
  have hcoe : (G (.shift r z) : HermiteSobolev.HDual → HermiteSobolev.HDual) =
      HermiteSobolev.dualSymmetry R (.shift r z) :=
    congrArg (fun T : HermiteSobolev.HDual →L[ℝ] HermiteSobolev.HDual =>
      (T : HermiteSobolev.HDual → HermiteSobolev.HDual)) (hG _)
  have hb : Continuous (HermiteSobolev.dualSymmetry R (.shift r z)) := by
    rw [← hcoe]
    exact (G (.shift r z)).continuous
  -- Assemble the product continuously, checking each function coordinate.
  apply Continuous.prodMk
  · exact hb.comp continuous_fst
  · apply continuous_pi
    intro lam
    change Continuous (fun p : FiniteStartLawSpace HermiteSobolev.HDual D (T + r) =>
    (p.2 lam).comp i)
    exact (ContinuousMap.continuous_precomp i).comp
      ((continuous_apply lam).comp continuous_snd)

/-- The window action of `extendedTranslation` is measurable. -/
theorem measurable_finiteStartWindowTranslation
    {ι : HermiteSobolev.Inclusion} {U : HermiteSobolev.L2Actions}
    (R : HermiteSobolev.TestActions ι U) (D : Set ℝ) (T r z : ℝ) :
    Measurable (finiteStartWindowTranslation R D T r z) := by
  -- Keep the product sigma algebra coordinates explicit; the arbitrary slope
  -- index need not make the topology's opens measurable.
  let i : C((Set.Ici T × ℝ) × (Set.Ici T × ℝ),
      (Set.Ici (T + r) × ℝ) × (Set.Ici (T + r) × ℝ)) :=
    ⟨fun q => ((⟨r + q.1.1.1, by
      change T + r ≤ r + q.1.1.1
      simpa only [add_comm] using add_le_add_left q.1.1.2 r⟩, z + q.1.2),
      (⟨r + q.2.1.1, by
      change T + r ≤ r + q.2.1.1
      simpa only [add_comm] using add_le_add_left q.2.1.2 r⟩, z + q.2.2)), by fun_prop⟩
  obtain ⟨G, hG, _⟩ := HermiteSobolev.TestActions.exists_unique_dualAutomorphisms ι U R
  have hcoe : (G (.shift r z) : HermiteSobolev.HDual → HermiteSobolev.HDual) =
      HermiteSobolev.dualSymmetry R (.shift r z) :=
    congrArg (fun T : HermiteSobolev.HDual →L[ℝ] HermiteSobolev.HDual =>
      (T : HermiteSobolev.HDual → HermiteSobolev.HDual)) (hG _)
  have hb : Measurable (HermiteSobolev.dualSymmetry R (.shift r z)) := by
    rw [← hcoe]
    exact (G (.shift r z)).continuous.measurable
  refine (hb.comp measurable_fst).prodMk (Measurable.of_eval fun lam => ?_)
  change Measurable (fun p : FiniteStartLawSpace HermiteSobolev.HDual D (T + r) =>
    (p.2 lam).comp i)
  exact (ContinuousMap.continuous_precomp i).measurable.comp
    ((measurable_pi_apply lam).comp measurable_snd)

/-- The actual finite-start law transforms using the accepted `finiteStartLaw`
start-kernel interface and `stationary_shift_log_ae`,
`finiteStartWindowTranslation`, simultaneously for all countably many slopes. -/
theorem finiteStartLaw_map_windowTranslation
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
    (D : Set ℝ) [Countable D] (V : BrownianStartFamily HermiteSobolev.HDual)
    (hV : ∀ S lam : ℝ, ∀ᵐ p ∂P.1.prod BM,
      is_brownian_start_solution (Z p.1) p.2 lam S (V (S, lam) p))
    (T r z : ℝ) (S : Set.Iic T)
    (hS : AEMeasurable (finiteStartLawReadout D T V S) (P.1.prod BM))
    (hSr : AEMeasurable (finiteStartLawReadout D (T + r) V
      ⟨S.1 + r, by change S.1 + r ≤ T + r; simpa only [add_comm] using add_le_add_left S.2 r⟩) (P.1.prod BM)) :
    (finiteStartLaw P.1 BM D (T + r) V ⟨S.1 + r, by change S.1 + r ≤ T + r; simpa only [add_comm] using add_le_add_left S.2 r⟩ hSr).map
      (finiteStartWindowTranslation R D T r z) = finiteStartLaw P.1 BM D T V S hS := by
  let θ := fun p : BrownianStartSample HermiteSobolev.HDual =>
    (HermiteSobolev.dualSymmetry R (.shift r z) p.1, PathLaws.reanchorPath z p.2)
  have hmp : MeasurePreserving θ (P.1.prod BM) (P.1.prod BM) :=
    stationary_shift_measurePreserving ι U R P BM hBM r z
  -- Countability combines the physical log identities for all slope coordinates.
  have hall : ∀ᵐ p ∂P.1.prod BM, ∀ lam : D, ∀ (t : Set.Ici (S : ℝ)) (x : ℝ),
      Real.log (brownianStartValue S (V (S, lam) (θ p)) t t.2 x) =
      Real.log (brownianStartValue (S + r) (V (S + r, lam) p) (t + r)
        (by simpa only [add_comm] using add_le_add_left t.2 r) (x + z)) -
          (p.2 z + (lam : ℝ) * z) := by
    apply ae_all_iff.mpr
    intro lam
    exact stationary_shift_log_ae ι U R P W hW hrecall Z hZ BM hBM V hV S lam r z
  have heq : (finiteStartWindowTranslation R D T r z ∘
      finiteStartLawReadout D (T + r) V ⟨S.1 + r, by change S.1 + r ≤ T + r; simpa only [add_comm] using add_le_add_left S.2 r⟩) =ᵐ[P.1.prod BM]
      (finiteStartLawReadout D T V S ∘ θ) := by
    filter_upwards [hall] with p hp
    dsimp only [Function.comp_apply, finiteStartLawReadout, finiteStartWindowTranslation, θ]
    refine Prod.ext rfl ?_
    funext lam
    ext q
    -- Subtracting two log heights cancels the common reanchoring factor.
    have h1 := hp lam ⟨q.1.1.1, S.2.trans q.1.1.2⟩ q.1.2
    have h2 := hp lam ⟨q.2.1.1, S.2.trans q.2.1.2⟩ q.2.2
    dsimp only [Function.comp_apply, finiteStartLawReadout, finiteStartWindowTranslation,
      finiteStartIncrements, ContinuousMap.coe_mk]
    dsimp only [θ] at h1 h2
    simp only [ContinuousMap.coe_mk, add_comm] at h1 h2 ⊢
    linarith only [h1, h2]
  -- Map the literal readouts and use preservation of the product sample law.
  rw [finiteStartLaw, Measure.mapₗ_mk_apply_of_aemeasurable hSr,
    finiteStartLaw, Measure.mapₗ_mk_apply_of_aemeasurable hS,
    AEMeasurable.map_map_of_aemeasurable
      (measurable_finiteStartWindowTranslation R D T r z).aemeasurable hSr]
  have hSmap : AEMeasurable (finiteStartLawReadout D T V S) ((P.1.prod BM).map θ) := by
    rw [hmp.map_eq]
    exact hS
  rw [Measure.map_congr heq,
    ← AEMeasurable.map_map_of_aemeasurable hSmap hmp.measurable.aemeasurable,
    hmp.map_eq]

/-- The start times of `finiteStartCesaroLaw` translate along closed half-lines. -/
def finiteStartTimeTranslation (T r : ℝ) : Set.Iic T ≃ᵐ Set.Iic (T + r) where
  toFun u := ⟨u.1 + r, by
    change u.1 + r ≤ T + r
    simpa only [add_comm] using add_le_add_left u.2 r⟩
  invFun u := ⟨u.1 - r, by
    change u.1 - r ≤ T
    have h := u.2
    change u.1 ≤ T + r at h
    linarith⟩
  left_inv u := by ext; simp only [add_sub_cancel_right]
  right_inv u := by ext; simp only [sub_add_cancel]
  measurable_toFun := (measurable_subtype_coe.add measurable_const).subtype_mk
  measurable_invFun := (measurable_subtype_coe.sub measurable_const).subtype_mk

/-- The restricted time measure in `finiteStartCesaroLaw` is preserved by
`finiteStartTimeTranslation`, including the finite starting endpoint. -/
theorem finiteStartCesaroLaw_time_translation (S T r : ℝ) :
    ((Measure.comap Subtype.val (volume : Measure ℝ) : Measure (Set.Iic T)).restrict
      {u | S ≤ u.1}).map (finiteStartTimeTranslation T r) =
    (Measure.comap Subtype.val (volume : Measure ℝ) : Measure (Set.Iic (T + r))).restrict
      {u | S + r ≤ u.1} := by
  let e := finiteStartTimeTranslation T r
  ext A hA
  have hl : MeasurableSet (e ⁻¹' A ∩ {u : Set.Iic T | S ≤ u.1}) :=
    (e.measurable hA).inter (measurableSet_Ici.preimage measurable_subtype_coe)
  have hr : MeasurableSet (A ∩ {u : Set.Iic (T + r) | S + r ≤ u.1}) :=
    hA.inter (measurableSet_Ici.preimage measurable_subtype_coe)
  -- Reduce the two subtype measures to Lebesgue measure on their images.
  rw [Measure.map_apply e.measurable hA, Measure.restrict_apply (e.measurable hA),
    Measure.restrict_apply hA,
    Measure.comap_apply _ Subtype.val_injective
      (fun _ hs => measurableSet_Iic.subtype_image hs) _ hl,
    Measure.comap_apply _ Subtype.val_injective
      (fun _ hs => measurableSet_Iic.subtype_image hs) _ hr]
  -- The first image is the inverse translate of the second image.
  have hset : Subtype.val '' (e ⁻¹' A ∩ {u : Set.Iic T | S ≤ u.1}) =
      (fun x : ℝ => x + r) ⁻¹'
        (Subtype.val '' (A ∩ {u : Set.Iic (T + r) | S + r ≤ u.1})) := by
    ext x
    constructor
    · rintro ⟨u, ⟨huA, huS⟩, rfl⟩
      refine ⟨e u, ⟨huA, ?_⟩, rfl⟩
      change S + r ≤ u.1 + r
      simpa only [add_comm] using add_le_add_left huS r
    · rintro ⟨u, ⟨huA, huS⟩, hu⟩
      have hxt : x ≤ T := by
        have ht := u.2
        change u.1 ≤ T + r at ht
        linarith
      have hxs : S ≤ x := by
        change S + r ≤ u.1 at huS
        linarith
      refine ⟨⟨x, hxt⟩, ⟨?_, hxs⟩, rfl⟩
      have he : e ⟨x, hxt⟩ = u := Subtype.ext hu.symm
      change e ⟨x, hxt⟩ ∈ A
      rw [he]
      exact huA
  rw [hset]
  have hm := Measure.map_apply (μ := (volume : Measure ℝ))
    (show Measurable (fun x : ℝ => x + r) from measurable_id.add measurable_const)
    (measurableSet_Iic.subtype_image hr)
  rw [← hm, map_add_right_eq_self]

/-- The actual normalized `finiteStartCesaroLaw` transforms by the window
translation, using `finiteStartLaw_map_windowTranslation` and
`finiteStartCesaroLaw_time_translation`. -/
theorem finiteStartCesaroLaw_map_windowTranslation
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
    (D : Set ℝ) [Countable D] (V : BrownianStartFamily HermiteSobolev.HDual)
    (hV : ∀ S lam : ℝ, ∀ᵐ p ∂P.1.prod BM,
      is_brownian_start_solution (Z p.1) p.2 lam S (V (S, lam) p))
    (T r z : ℝ) (S : Set.Iio T)
    (hT : ∀ u : Set.Iic T, AEMeasurable (finiteStartLawReadout D T V u) (P.1.prod BM))
    (hTr : ∀ u : Set.Iic (T + r),
      AEMeasurable (finiteStartLawReadout D (T + r) V u) (P.1.prod BM))
    (kT : Measurable (fun u => finiteStartLaw P.1 BM D T V u (hT u)))
    (kTr : Measurable (fun u => finiteStartLaw P.1 BM D (T + r) V u (hTr u))) :
    (finiteStartCesaroLaw P.1 BM D (T + r) V hTr kTr
      ⟨S.1 + r, by change S.1 + r < T + r; simpa only [add_comm] using add_lt_add_left S.2 r⟩).map
      (finiteStartWindowTranslation R D T r z) =
      finiteStartCesaroLaw P.1 BM D T V hT kT S := by
  let e := finiteStartTimeTranslation T r
  let f := finiteStartWindowTranslation R D T r z
  have hf : Measurable f := measurable_finiteStartWindowTranslation R D T r z
  -- Translate the raw time measure, then compare every finite-start kernel.
  have hbind : (((Measure.comap Subtype.val (volume : Measure ℝ) : Measure (Set.Iic (T + r))).restrict
      {u | S.1 + r ≤ u.1}).bind (finiteStartLawKernel P.1 BM D (T + r) V hTr kTr)).map f =
      (((Measure.comap Subtype.val (volume : Measure ℝ) : Measure (Set.Iic T)).restrict
      {u | S.1 ≤ u.1}).bind (finiteStartLawKernel P.1 BM D T V hT kT)) := by
    ext A hA
    rw [Measure.map_apply hf hA,
      Measure.bind_apply (hf hA) (finiteStartLawKernel P.1 BM D (T + r) V hTr kTr).aemeasurable,
      Measure.bind_apply hA (finiteStartLawKernel P.1 BM D T V hT kT).aemeasurable,
      ← finiteStartCesaroLaw_time_translation S T r,
      lintegral_map ((finiteStartLawKernel P.1 BM D (T + r) V hTr kTr).measurable_coe (hf hA)) e.measurable]
    apply lintegral_congr
    intro u
    change finiteStartLaw P.1 BM D (T + r) V (e u) (hTr (e u)) (f ⁻¹' A) =
      finiteStartLaw P.1 BM D T V u (hT u) A
    rw [← Measure.map_apply hf hA]
    exact congrArg (fun μ : Measure (FiniteStartLawSpace HermiteSobolev.HDual D T) => μ A)
      (finiteStartLaw_map_windowTranslation ι U R P W hW hrecall Z hZ BM hBM D V hV
        T r z u (hT u) (hTr (e u)))
  -- Translating both endpoints leaves the interval length and normalization unchanged.
  have hlen : (T + r) - (S.1 + r) = T - S.1 := by ring
  change Measure.map f ((ENNReal.ofReal ((T + r) - (S.1 + r)))⁻¹ • _) = _
  rw [Measure.map_smul _ hf.aemeasurable, hlen, hbind]
  rfl

/-- The measurable equivalence `finiteStartTimeTranslation` preserves the
closed-half-line time measures underlying `finiteStartCesaroLaw`. -/
theorem finiteStartTimeTranslation_measurePreserving (T r : ℝ) :
    MeasurePreserving (finiteStartTimeTranslation T r)
      (Measure.comap Subtype.val (volume : Measure ℝ) : Measure (Set.Iic T))
      (Measure.comap Subtype.val (volume : Measure ℝ) : Measure (Set.Iic (T + r))) := by
  let e := finiteStartTimeTranslation T r
  refine ⟨e.measurable, ?_⟩
  ext A hA
  -- Express the subtype measures as Lebesgue measures of their images.
  rw [Measure.map_apply e.measurable hA,
    Measure.comap_apply _ Subtype.val_injective
      (fun _ hs => measurableSet_Iic.subtype_image hs) _ (e.measurable hA),
    Measure.comap_apply _ Subtype.val_injective
      (fun _ hs => measurableSet_Iic.subtype_image hs) _ hA]
  have hset : Subtype.val '' (e ⁻¹' A) =
      (fun x : ℝ => x + r) ⁻¹' (Subtype.val '' A) := by
    ext x
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨e u, hu, rfl⟩
    · rintro ⟨u, huA, hu⟩
      have hxt : x ≤ T := by
        have ht := u.2
        change u.1 ≤ T + r at ht
        linarith
      refine ⟨⟨x, hxt⟩, ?_, rfl⟩
      change e ⟨x, hxt⟩ ∈ A
      have he : e ⟨x, hxt⟩ = u := Subtype.ext hu.symm
      rw [he]
      exact huA
  -- Translation invariance of volume proves preservation.
  rw [hset]
  have hm := Measure.map_apply (μ := (volume : Measure ℝ))
    (show Measurable (fun x : ℝ => x + r) from measurable_id.add measurable_const)
    (measurableSet_Iic.subtype_image hA)
  rw [← hm, map_add_right_eq_self]

end KPZErgodicity

end
