module

public import KPZErgodicity.Main.Busemann.ShiftRatio
public import KPZErgodicity.Main.Green.BrownianSpatialIncrementBlocks
public import KPZErgodicity.Main.Busemann.BrownianStartProofsAux
public import HermiteSobolev.Measure.CompletedEvents

@[expose] public section

open MeasureTheory ProbabilityTheory Filter

namespace KPZErgodicity

/-- The product shift preserves the canonical noise and the reanchored Brownian
path law. This is the shift-sign pattern of `is_point_source_ratio_shift_ae`,
with `IsTwoSidedBrownianReal.reanchor_provider`, as in the spatial approach
run record. -/
theorem stationary_spatial_shift_measurePreserving
    (ι : HermiteSobolev.Inclusion) (U : HermiteSobolev.L2Actions)
    (R : HermiteSobolev.TestActions ι U) (P : HermiteSobolev.CanonicalMeasure ι)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (z : ℝ) :
    MeasurePreserving
      (fun p : HermiteSobolev.HDual × C(ℝ, ℝ) =>
        (HermiteSobolev.dualSymmetry R (.shift 0 z) p.1, PathLaws.reanchorPath z p.2))
      (P.1.prod BM) (P.1.prod BM) := by
  let : IsProbabilityMeasure P.1 := P.property.1
  -- Preserve each coordinate, then take the actual product law.
  obtain ⟨G, hG, _⟩ := HermiteSobolev.TestActions.exists_unique_dualAutomorphisms ι U R
  have hcoe : (G (.shift 0 z) : HermiteSobolev.HDual → HermiteSobolev.HDual) =
      HermiteSobolev.dualSymmetry R (.shift 0 z) :=
    congrArg (fun T : HermiteSobolev.HDual →L[ℝ] HermiteSobolev.HDual =>
      (T : HermiteSobolev.HDual → HermiteSobolev.HDual)) (hG _)
  have hn : MeasurePreserving (HermiteSobolev.dualSymmetry R (.shift 0 z)) P.1 P.1 := by
    have hp := HermiteSobolev.generated_dual_group_measurePreserving
      ι U R P G hG _ (Subgroup.subset_closure ⟨.shift 0 z, rfl⟩)
    change MeasurePreserving (G (.shift 0 z) : HermiteSobolev.HDual → HermiteSobolev.HDual) P.1 P.1 at hp
    rw [hcoe] at hp
    exact hp
  have hb := (PathLaws.isTwoSidedBrownianReal_iff_drift_one_zero_provider BM (fun B => B)).mpr hBM
  have hr : MeasurePreserving (PathLaws.reanchorPath z) BM BM := by
    refine ⟨(PathLaws.continuous_reanchorPath_provider z).measurable, ?_⟩
    have hmap := (hb.reanchor_provider z).2.map_eq
    change BM.map (PathLaws.reanchorPath z) = BM.map id at hmap
    simpa only [Measure.map_id] using hmap
  exact hn.prod hr

/-- Completion of the actual product law is preserved, by
`stationary_spatial_shift_measurePreserving` and `MeasurePreserving.completion_self`;
see the spatial approach run record. -/
theorem stationary_spatial_shift_measurePreserving_completion
    (ι : HermiteSobolev.Inclusion) (U : HermiteSobolev.L2Actions)
    (R : HermiteSobolev.TestActions ι U) (P : HermiteSobolev.CanonicalMeasure ι)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (z : ℝ) :
    @MeasurePreserving (NullMeasurableSpace (HermiteSobolev.HDual × C(ℝ, ℝ)) (P.1.prod BM))
      (NullMeasurableSpace (HermiteSobolev.HDual × C(ℝ, ℝ)) (P.1.prod BM)) _ _
      (fun p => (HermiteSobolev.dualSymmetry R (.shift 0 z) p.1, PathLaws.reanchorPath z p.2))
      (P.1.prod BM).completion (P.1.prod BM).completion :=
  (stationary_spatial_shift_measurePreserving ι U R P BM hBM z).completion_self

/-- The physical Green kernel transforms under the same spatial shift as in
`is_point_source_ratio_shift_ae`, using
`greenFunction_and_normalizedGreen_shift_covariance`; see the spatial approach
run record. -/
theorem stationary_spatial_shift_green_ae
    (ι : HermiteSobolev.Inclusion) (U : HermiteSobolev.L2Actions)
    (R : HermiteSobolev.TestActions ι U) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z) (z : ℝ) :
    ∀ᵐ ω ∂P.1, ∀ (s y t x : ℝ) (h : s < t),
      GreensCDRP.greenFunction (Z (HermiteSobolev.dualSymmetry R (.shift 0 z) ω))
        1 s y t x h = GreensCDRP.greenFunction (Z ω) 1 s (y + z) t (x + z) h := by
  let : IsProbabilityMeasure P.1 := P.property.1
  obtain ⟨G, hG, _⟩ := HermiteSobolev.TestActions.exists_unique_dualAutomorphisms ι U R
  have hcoe (q : HermiteSobolev.Symmetry) :
      (G q : HermiteSobolev.HDual → HermiteSobolev.HDual) =
        HermiteSobolev.dualSymmetry R q :=
    congrArg (fun T : HermiteSobolev.HDual →L[ℝ] HermiteSobolev.HDual =>
      (T : HermiteSobolev.HDual → HermiteSobolev.HDual)) (hG q)
  have hmp : MeasurePreserving (HermiteSobolev.dualSymmetry R (.shift 0 z)) P.1 P.1 := by
    have hp := HermiteSobolev.generated_dual_group_measurePreserving
      ι U R P G hG _ (Subgroup.subset_closure ⟨.shift 0 z, rfl⟩)
    change MeasurePreserving (G (.shift 0 z) : HermiteSobolev.HDual → HermiteSobolev.HDual) P.1 P.1 at hp
    rwa [hcoe] at hp
  have hnoise (f g : HermiteSobolev.L2)
      (hg : (g : ℝ × ℝ → ℝ) =ᵐ[volume] GreensCDRP.shiftFun 0 (-z) f) :
      (fun ω => W f (HermiteSobolev.dualSymmetry R (.shift 0 z) ω)) =ᵐ[P.1] W g := by
    -- The dual shift acts on noise by its inverse, so covariance requires spatial parameter −z.
    have heq : U.1 (.shift 0 (-z)) f = g :=
      Lp.ext ((U.property (.shift 0 (-z)) f).trans hg.symm)
    filter_upwards [HermiteSobolev.white_noise_symmetry
      ι U R P W hW hrecall G hG (.shift 0 z) f] with ω hω
    change W f ((G (.shift 0 z) : HermiteSobolev.HDual → HermiteSobolev.HDual) ω) = _ at hω
    rw [hcoe] at hω
    simpa only [HermiteSobolev.inverseSymmetry, neg_zero, heq] using hω
  have hcov := GreensCDRP.greenFunction_and_normalizedGreen_shift_covariance
    HermiteSobolev.HDual P.1 W hW Z hZ 0 (-z)
    (HermiteSobolev.dualSymmetry R (.shift 0 z)) hmp hnoise
  -- Green covariance then moves both spatial endpoints forward by z.
  filter_upwards [hcov] with ω hω
  intro s y t x h
  have hg := hω.2 s (y + z) t (x + z) 1 h
  simpa only [add_zero, add_neg_cancel_right, GreensCDRP.greenFunction,
    GreensCDRP.normalizedGreen] using hg

/-- The common Brownian-start solution transforms under the spatial shift.
This uses `stationary_spatial_shift_green_ae`, the Brownian reanchoring law,
and the `is_point_source_ratio_shift_ae` sign pattern, as in the spatial
approach run record. -/
theorem stationary_spatial_shift_log_ae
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
    (V : BrownianStartSample HermiteSobolev.HDual → BrownianStartSolution)
    (hV : ∀ᵐ p ∂P.1.prod BM, is_brownian_start_solution (Z p.1) p.2 0 0 (V p))
    (z : ℝ) :
    ∀ᵐ p ∂P.1.prod BM, ∀ (t : Set.Ici (0 : ℝ)) (x : ℝ),
      Real.log (brownianStartValue 0
        (V (HermiteSobolev.dualSymmetry R (.shift 0 z) p.1,
          PathLaws.reanchorPath z p.2)) t t.2 x) =
      Real.log (brownianStartValue 0 (V p) t t.2 (x + z)) - p.2 z := by
  let : IsProbabilityMeasure P.1 := P.property.1
  let θ := fun p : BrownianStartSample HermiteSobolev.HDual =>
    (HermiteSobolev.dualSymmetry R (.shift 0 z) p.1, PathLaws.reanchorPath z p.2)
  have hmp : MeasurePreserving θ (P.1.prod BM) (P.1.prod BM) :=
    stationary_spatial_shift_measurePreserving ι U R P BM hBM z
  -- Product preservation transfers both the original and shifted solution equations to one full event.
  have hg := (Measure.quasiMeasurePreserving_fst (μ := P.1) (ν := BM)).ae
    (stationary_spatial_shift_green_ae ι U R P W hW hrecall Z hZ z)
  filter_upwards [hg, hV, hmp.quasiMeasurePreserving.ae hV] with p hp hv hvθ
  intro t x
  by_cases ht : (t : ℝ) = 0
  · -- At the initial time use the actual reanchored profile.
    have h0 : t = ⟨0, le_rfl⟩ := Subtype.ext ht
    subst t
    have ha : brownianStartValue 0 (V (θ p)) 0 le_rfl x =
        (brownianTiltFamily (θ p).2 0).1 x := by
      simpa only [brownianStartValue, sub_self] using hvθ.1 x
    have hb : brownianStartValue 0 (V p) 0 le_rfl (x + z) =
        (brownianTiltFamily p.2 0).1 (x + z) := by
      simpa only [brownianStartValue, sub_self] using hv.1 (x + z)
    rw [ha, hb]
    simp only [brownianTiltFamily, KPZInvariance.initialProfile, zero_mul, add_zero, Real.log_exp,
      PathLaws.reanchorPath, ContinuousMap.coe_mk, θ]
  · -- Translate the integral by z, extracting exp (-B z).
    have hpos : 0 < (t : ℝ) := lt_of_le_of_ne t.2 (Ne.symm ht)
    have ha := (brownianStartValue_solution (Z (θ p).1) (θ p).2 0 0
      (V (θ p)) hvθ t hpos x).2.2.2.2.2.2
    have hb := (brownianStartValue_solution (Z p.1) p.2 0 0
      (V p) hv t hpos (x + z)).2.2.2.2.2.2
    have hi : brownianStartValue 0 (V (θ p)) t t.2 x =
        Real.exp (-p.2 z) * brownianStartValue 0 (V p) t t.2 (x + z) := by
      -- Reanchoring contributes the constant exp (−B z), while translation invariance preserves volume.
      rw [ha, hb, ← MeasureTheory.integral_const_mul]
      calc
        _ = ∫ y : ℝ, (Real.exp (-p.2 z) *
            (GreensCDRP.greenFunction (Z p.1) 1 0 (y + z) t (x + z) hpos *
              Real.exp (p.2 (y + z)))) := by
          apply integral_congr_ae
          filter_upwards [] with y
          rw [hp 0 y t x hpos]
          simp only [brownianTiltFamily, KPZInvariance.initialProfile, zero_mul, add_zero, θ,
            PathLaws.reanchorPath, ContinuousMap.coe_mk, Real.exp_sub, Real.exp_neg]
          ring
        _ = _ := by
          simpa only [brownianTiltFamily, KPZInvariance.initialProfile, ContinuousMap.coe_mk, zero_mul, add_zero] using
            (integral_add_right_eq_self (μ := volume) (fun y : ℝ => Real.exp (-p.2 z) *
              (GreensCDRP.greenFunction (Z p.1) 1 0 y t (x + z) hpos * Real.exp (p.2 y))) z)
    have hvpos : 0 < brownianStartValue 0 (V p) t t.2 (x + z) := (V p).2 _
    -- Positivity permits taking logarithms, where the shared Brownian term cancels.
    rw [hi, Real.log_mul (Real.exp_ne_zero _) (ne_of_gt hvpos), Real.log_exp]
    ring

section Consequences

variable (ι : HermiteSobolev.Inclusion) (U : HermiteSobolev.L2Actions)
    (R : HermiteSobolev.TestActions ι U) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (V : BrownianStartSample HermiteSobolev.HDual → BrownianStartSolution)
    (hV : ∀ᵐ p ∂P.1.prod BM, is_brownian_start_solution (Z p.1) p.2 0 0 (V p))

include W hW hrecall Z hZ hBM hV

/-- The one-unit log-height increment has the spatial orbit property on the
same event as `stationary_spatial_shift_log_ae`; that result uses the Green
covariance, Brownian reanchoring and the shift sign in
`is_point_source_ratio_shift_ae`, as in the spatial approach run record. -/
theorem stationary_spatial_shift_increment_ae (z : ℝ) :
    ∀ᵐ p ∂P.1.prod BM,
      (∀ (t : Set.Ici (0 : ℝ)) (x : ℝ),
        Real.log (brownianStartValue 0
          (V (HermiteSobolev.dualSymmetry R (.shift 0 z) p.1,
            PathLaws.reanchorPath z p.2)) t t.2 x) =
        Real.log (brownianStartValue 0 (V p) t t.2 (x + z)) - p.2 z) ∧
      ∀ x : ℝ,
        (Real.log (brownianStartValue 0
          (V (HermiteSobolev.dualSymmetry R (.shift 0 z) p.1,
            PathLaws.reanchorPath z p.2)) 1 (by norm_num) x) -
         Real.log (brownianStartValue 0
          (V (HermiteSobolev.dualSymmetry R (.shift 0 z) p.1,
            PathLaws.reanchorPath z p.2)) 0 le_rfl x)) =
        (Real.log (brownianStartValue 0 (V p) 1 (by norm_num) (x + z)) -
         Real.log (brownianStartValue 0 (V p) 0 le_rfl (x + z))) := by
  filter_upwards [stationary_spatial_shift_log_ae ι U R P W hW hrecall Z hZ BM hBM V hV z]
    with p hp
  refine ⟨hp, ?_⟩
  intro x
  have h1 := hp ⟨1, by norm_num⟩ x
  have h0 := hp ⟨0, le_rfl⟩ x
  -- Subtracting the time-zero identity from the time-one identity cancels the fixed shift term.
  dsimp only at h1 h0
  linarith only [h1, h0]

/-- The common fixed-shift covariance and increment event also holds for the
completion of the product, by `stationary_spatial_shift_increment_ae` and
`Measure.ae_completion`; see the spatial approach run record. -/
theorem stationary_spatial_shift_increment_completion_ae (z : ℝ) :
    ∀ᵐ (p : NullMeasurableSpace (HermiteSobolev.HDual × C(ℝ, ℝ)) (P.1.prod BM))
      ∂(P.1.prod BM).completion,
      (∀ (t : Set.Ici (0 : ℝ)) (x : ℝ),
        Real.log (brownianStartValue 0
          (V (HermiteSobolev.dualSymmetry R (.shift 0 z) p.1,
            PathLaws.reanchorPath z p.2)) t t.2 x) =
        Real.log (brownianStartValue 0 (V p) t t.2 (x + z)) - p.2 z) ∧
      ∀ x : ℝ,
        (Real.log (brownianStartValue 0
          (V (HermiteSobolev.dualSymmetry R (.shift 0 z) p.1,
            PathLaws.reanchorPath z p.2)) 1 (by norm_num) x) -
         Real.log (brownianStartValue 0
          (V (HermiteSobolev.dualSymmetry R (.shift 0 z) p.1,
            PathLaws.reanchorPath z p.2)) 0 le_rfl x)) =
        (Real.log (brownianStartValue 0 (V p) 1 (by norm_num) (x + z)) -
         Real.log (brownianStartValue 0 (V p) 0 le_rfl (x + z))) := by
  rw [Measure.ae_completion]
  exact stationary_spatial_shift_increment_ae ι U R P W hW hrecall Z hZ BM hBM V hV z

/-- The integer shifts simultaneously generate all integer spatial sites from
zero, by `stationary_spatial_shift_increment_ae`, on the completed actual
product law as in the spatial approach run record. -/
theorem stationary_spatial_shift_integer_orbit_completion_ae :
    ∀ᵐ (p : NullMeasurableSpace (HermiteSobolev.HDual × C(ℝ, ℝ)) (P.1.prod BM))
      ∂(P.1.prod BM).completion, ∀ j : ℤ,
      (Real.log (brownianStartValue 0
        (V (HermiteSobolev.dualSymmetry R (.shift 0 (j : ℝ)) p.1,
          PathLaws.reanchorPath (j : ℝ) p.2)) 1 (by norm_num) 0) -
       Real.log (brownianStartValue 0
        (V (HermiteSobolev.dualSymmetry R (.shift 0 (j : ℝ)) p.1,
          PathLaws.reanchorPath (j : ℝ) p.2)) 0 le_rfl 0)) =
      (Real.log (brownianStartValue 0 (V p) 1 (by norm_num) (j : ℝ)) -
       Real.log (brownianStartValue 0 (V p) 0 le_rfl (j : ℝ))) := by
  rw [Measure.ae_completion]
  change ∀ᵐ (p : BrownianStartSample HermiteSobolev.HDual) ∂P.1.prod BM, _
  -- Countability of ℤ lets the fixed-shift full-measure events hold simultaneously for every integer.
  apply ae_all_iff.mpr
  intro j
  filter_upwards [stationary_spatial_shift_increment_ae ι U R P W hW hrecall Z hZ BM hBM V hV j]
    with p hp
  simpa only [zero_add] using hp.2 0

end Consequences

end KPZErgodicity

end
