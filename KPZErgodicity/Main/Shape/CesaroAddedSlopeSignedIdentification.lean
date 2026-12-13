module

public import KPZErgodicity.Main.Busemann.CesaroEnlargedSlopeLaw
public import KPZErgodicity.Main.Provider.ExtendedBusemann.ExistsSignedBusemannExtension
public import KPZErgodicity.Frozen.Main.CocycleDrift.IsDenseSignedExtension
public import KPZErgodicity.Main.Shape.CesaroDenseSpatialShape
public import KPZErgodicity.Main.Provider.RecoveryIntegrals.RecoveryIntegralsContinuous

@[expose] public section

namespace KPZErgodicity

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

/-- Dense filtered limits preserve the cocycle identity, using the nontrivial
side filters from `dense_slope_left_neBot` and `dense_slope_right_neBot`. -/
theorem dense_signed_limit_additive (D : Set ℝ) (hdense : Dense D)
    (c : D → ContinuousCocycle) (lam : ℝ) (sig : BusemannSign)
    (b : ContinuousCocycle)
    (hlim : ∀ q, dense_signed_limit D c lam sig q (b q))
    (hadd : ∀ a x y z, c a (x,y) + c a (y,z) = c a (x,z)) :
    ∀ x y z, b (x,y) + b (y,z) = b (x,z) := by
  intro x y z
  cases sig with
  | minus =>
    let _ := dense_slope_left_neBot D hdense lam
    exact tendsto_nhds_unique (((hlim (x,y)).add (hlim (y,z))).congr'
      (Eventually.of_forall fun a => hadd a x y z)) (hlim (x,z))
  | plus =>
    let _ := dense_slope_right_neBot D hdense lam
    exact tendsto_nhds_unique (((hlim (x,y)).add (hlim (y,z))).congr'
      (Eventually.of_forall fun a => hadd a x y z)) (hlim (x,z))

/-- At a fixed time the two signed limits agree spatially, by the equal-means
result `extended_signed_spatial_sides_ae_eq`. -/
theorem cesaro_supplied_signed_spatial_sides_ae_eq
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (D : Set ℝ) [Countable D] (hdense : Dense D) (lam t : ℝ)
    (ν : Measure (ExtendedSpace HermiteSobolev.HDual D))
    (hconstructed : is_cesaro_limit_law P BM D Z ν)
    (F : ExtendedSpace HermiteSobolev.HDual D → SignedCocycle)
    (hF : is_dense_signed_extension ν F) :
    ∀ᵐ p ∂extendedProbability ν, ∀ x y : ℝ,
      F p lam .minus ((t,x),(t,y)) = F p lam .plus ((t,x),(t,y)) := by
  classical
  obtain ⟨U, hreadout, hkernel, hU, Sseq, hprob, hS, hweak⟩ := hconstructed
  let : IsProbabilityMeasure ν := hprob
  let : IsProbabilityMeasure P.1 := P.2.1
  let : PolishSpace HermiteSobolev.HDual := HermiteSobolev.polishSpace_HDual
  -- The constructed law has the finite-start future-pair marginals.
  have hpair (T S : ℝ) (hST : S ≤ T) (a : D) :
      IdentDistrib (extendedFuturePair Z T a)
        (fun p : BrownianStartSample HermiteSobolev.HDual =>
          (brownianFutureGreen (Z p.1) T, finiteStartIncrements S T hST (U (S, a) p)))
        ν (P.1.prod BM) := by
    have heq := cesaro_limit_map_futurePair ι P W hW Z hZ BM hBM D T U hU
      (hreadout T) (hkernel T) ν Sseq hS (hweak T) a
    have hj := finite_start_joint_future_law_provider P.1 W hW Z hZ BM hBM a S T hST
      (fun p => U (S, a) p) (fun p => U (T, a) p) (hU S a) (hU T a)
    let : LocallyCompactSpace (Set.Ici T) := isClosed_Ici.locallyCompactSpace
    have hc := continuous_extendedFutureRestriction D T
    have hg : Measurable (fun ω => brownianFutureGreen (Z ω) T) :=
      (measurable_futureGreen_noiseSigma P.1 W Z hZ T).mono
        (GreensCDRP.noiseSigma_le P.1 W hW.1 _ _ _) le_rfl
    have hm : Measurable (extendedFuturePair Z T a) :=
      (hg.comp measurable_fst).prodMk (((measurable_pi_apply a).comp measurable_snd).comp hc.measurable)
    exact (IdentDistrib.mk hm.aemeasurable hj.aemeasurable_snd heq).trans hj.symm
  have ha := cesaro_limit_cocycle_completed_ae ι P BM D U hreadout hkernel ν Sseq hS hweak
  have ho := cesaro_limit_slope_order_completed_ae ι P W hW Z hZ BM hBM D U hU
    hreadout hkernel ν Sseq hS hweak
  let profile (sig : BusemannSign) (p : ExtendedSpace HermiteSobolev.HDual D) : C(ℝ, ℝ) :=
    ⟨fun x => F p lam sig ((t,0),(t,x)), by fun_prop⟩
  -- Dense limits inherit additivity, so anchored profiles have the required increments.
  have hprof (sig : BusemannSign) : ∀ᵐ p ∂extendedProbability ν, ∀ x y : ℝ,
      dense_signed_limit D (extendedBusemann p) lam sig ((t,x),(t,y))
        (profile sig p y - profile sig p x) := by
    filter_upwards [hF, ha] with p hp hpa
    have hb := dense_signed_limit_additive D hdense (extendedBusemann p) lam sig
      (F p lam sig) (hp lam sig) (fun a => (hpa a).1)
    intro x y
    have heq : profile sig p y - profile sig p x = F p lam sig ((t,x),(t,y)) := by
      have h := hb (t,0) (t,x) (t,y)
      dsimp [profile]
      linarith only [h]
    rw [heq]
    exact hp lam sig ((t,x),(t,y))
  -- Equal Brownian means and order give equality of the two profiles.
  have hs := extended_signed_spatial_sides_ae_eq ι P W hW Z hZ BM hBM D hdense U hU ν hpair
    t lam (profile .minus) (profile .plus) (hprof .minus) (hprof .plus) (by
      filter_upwards [ho] with p hp
      exact fun a b hab x y hxy => hp a b hab t x y hxy) (by
      filter_upwards [ha] with p hp
      exact fun a x y => (hp a).2.2 (t,x) (t,y))
  filter_upwards [hs, hF, ha] with p hs' hp hpa
  intro x y
  have hl := dense_signed_limit_additive D hdense (extendedBusemann p) lam .minus
    (F p lam .minus) (hp lam .minus) (fun a => (hpa a).1) (t,0) (t,x) (t,y)
  have hr := dense_signed_limit_additive D hdense (extendedBusemann p) lam .plus
    (F p lam .plus) (hp lam .plus) (fun a => (hpa a).1) (t,0) (t,x) (t,y)
  have he := hs' x y
  dsimp [profile] at he
  linarith only [hl, hr, he]
/-- The exact slope projection in `exists_cesaro_limit_law_enlarged_slope`
preserves the completed laws as well. -/
theorem completed_enlarged_slope_projection
    (D : Set ℝ) (lam : ℝ)
    (ν : Measure (ExtendedSpace HermiteSobolev.HDual D))
    (μ : Measure (ExtendedSpace HermiteSobolev.HDual (insert lam D)))
    (hmap : μ.map (fun p => (p.1, fun l : D =>
      p.2 ⟨l.1, subset_insert lam D l.2⟩)) = ν) :
    @MeasurePreserving _ _ (extendedSigma μ) (extendedSigma ν)
      (fun p => (p.1, fun l : D => p.2 ⟨l.1, subset_insert lam D l.2⟩))
      (extendedProbability μ) (extendedProbability ν) := by
  -- The literal restriction is measurable and has the prescribed pushforward.
  have h := measurable_extendedSlopeProjection (Ω := HermiteSobolev.HDual)
    D (insert lam D) (subset_insert lam D)
  -- Completion preserves a measure-preserving map between different spaces.
  exact measure_preserving_completion ⟨h, hmap⟩

/-- The order squeeze used in `extended_signed_spatial_brownian_law_of_mem`,
with an inserted coordinate and the literal restriction to the original set. -/
theorem inserted_slope_spatial_eq_of_side_limits
    (D : Set ℝ) (hdense : Dense D) (lam t x y : ℝ)
    (p : ExtendedSpace HermiteSobolev.HDual (insert lam D)) (v : ℝ)
    (hleft : dense_signed_limit D
      (fun l => extendedBusemann p ⟨l.1, subset_insert lam D l.2⟩)
      lam .minus ((t,x),(t,y)) v)
    (hright : dense_signed_limit D
      (fun l => extendedBusemann p ⟨l.1, subset_insert lam D l.2⟩)
      lam .plus ((t,x),(t,y)) v)
    (horder : ∀ (a b : ↥(insert lam D)), (a : ℝ) ≤ b →
      extendedBusemann p a ((t,x),(t,y)) ≤ extendedBusemann p b ((t,x),(t,y))) :
    extendedBusemann p ⟨lam, mem_insert lam D⟩ ((t,x),(t,y)) = v := by
  -- Approach the inserted slope from both sides through the original dense set.
  obtain ⟨l, r, _, _, hlr, hl, hr⟩ := exists_dense_slope_strict_approaches D hdense lam
  have hlow : v ≤ extendedBusemann p ⟨lam, mem_insert lam D⟩ ((t,x),(t,y)) := by
    apply le_of_tendsto (hleft.comp hl)
    exact Eventually.of_forall fun n => horder
      ⟨(l n).1, subset_insert lam D (l n).2⟩ ⟨lam, mem_insert lam D⟩
      (le_of_lt (hlr n).1)
  have hupp : extendedBusemann p ⟨lam, mem_insert lam D⟩ ((t,x),(t,y)) ≤ v := by
    apply ge_of_tendsto (hright.comp hr)
    exact Eventually.of_forall fun n => horder
      ⟨lam, mem_insert lam D⟩ ⟨(r n).1, subset_insert lam D (r n).2⟩
      (le_of_lt (hlr n).2)
  exact le_antisymm hupp hlow

/-- Pull the fixed-time side equality through the projection and squeeze the
inserted coordinate, using `completed_enlarged_slope_projection` and
`inserted_slope_spatial_eq_of_side_limits`. -/
theorem inserted_slope_spatial_eq_of_side_event
    (D : Set ℝ) (hdense : Dense D) (lam t : ℝ)
    (ν : Measure (ExtendedSpace HermiteSobolev.HDual D))
    (μ : Measure (ExtendedSpace HermiteSobolev.HDual (insert lam D)))
    (hmap : μ.map (fun p => (p.1, fun l : D =>
      p.2 ⟨l.1, subset_insert lam D l.2⟩)) = ν)
    (F : ExtendedSpace HermiteSobolev.HDual D → SignedCocycle)
    (hF : is_dense_signed_extension ν F)
    (hside : ∀ᵐ p ∂extendedProbability ν, ∀ x y : ℝ,
      F p lam .minus ((t,x),(t,y)) = F p lam .plus ((t,x),(t,y)))
    (horder : ∀ᵐ p ∂extendedProbability μ,
      ∀ (a b : ↥(insert lam D)), (a : ℝ) ≤ b → ∀ x y : ℝ, x ≤ y →
        extendedBusemann p a ((t,x),(t,y)) ≤ extendedBusemann p b ((t,x),(t,y))) :
    ∀ᵐ p ∂extendedProbability μ, ∀ x y : ℝ, x ≤ y →
      extendedBusemann p ⟨lam, mem_insert lam D⟩ ((t,x),(t,y)) =
        F (p.1, fun l : D => p.2 ⟨l.1, subset_insert lam D l.2⟩)
          lam .minus ((t,x),(t,y)) := by
  let : MeasurableSpace (ExtendedSpace HermiteSobolev.HDual D) := extendedSigma ν
  let : MeasurableSpace (ExtendedSpace HermiteSobolev.HDual (insert lam D)) := extendedSigma μ
  -- Pull back both original-law events using the completed projection.
  have hp := (completed_enlarged_slope_projection D lam ν μ hmap).quasiMeasurePreserving
  filter_upwards [hp.ae hF, hp.ae hside, horder] with p hlim hsame hord
  intro x y hxy
  -- The equal side limits bound the inserted coordinate from both sides.
  apply inserted_slope_spatial_eq_of_side_limits D hdense lam t x y p
  · exact hlim lam .minus ((t,x),(t,y))
  · rw [hsame x y]
    exact hlim lam .plus ((t,x),(t,y))
  · intro a b hab
    exact hord a b hab x y hxy

/-- The spatial squeeze for the actual enlarged Cesàro law, using its order
event from `cesaro_limit_slope_order_completed_ae`. -/
theorem cesaro_inserted_slope_spatial_eq_of_side_event
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (D : Set ℝ) [Countable D] (hdense : Dense D) (lam t : ℝ)
    (ν : Measure (ExtendedSpace HermiteSobolev.HDual D))
    (μ : Measure (ExtendedSpace HermiteSobolev.HDual (insert lam D)))
    (hmap : μ.map (fun p => (p.1, fun l : D =>
      p.2 ⟨l.1, subset_insert lam D l.2⟩)) = ν)
    (hconstructed : is_cesaro_limit_law P BM (insert lam D) Z μ)
    (F : ExtendedSpace HermiteSobolev.HDual D → SignedCocycle)
    (hF : is_dense_signed_extension ν F)
    (hside : ∀ᵐ p ∂extendedProbability ν, ∀ x y : ℝ,
      F p lam .minus ((t,x),(t,y)) = F p lam .plus ((t,x),(t,y))) :
    ∀ᵐ p ∂extendedProbability μ, ∀ x y : ℝ, x ≤ y →
      extendedBusemann p ⟨lam, mem_insert lam D⟩ ((t,x),(t,y)) =
        F (p.1, fun l : D => p.2 ⟨l.1, subset_insert lam D l.2⟩)
          lam .minus ((t,x),(t,y)) := by
  classical
  let : Countable ↥(insert lam D) := (Set.to_countable D |>.insert lam).to_subtype
  obtain ⟨U, hreadout, hkernel, hU, S, hμ, hS, hweak⟩ := hconstructed
  let : IsProbabilityMeasure μ := hμ
  -- The constructed enlarged law supplies the order on its own coordinates.
  have ho := cesaro_limit_slope_order_completed_ae ι P W hW Z hZ BM hBM
    (insert lam D) U hU hreadout hkernel μ S hS hweak
  apply inserted_slope_spatial_eq_of_side_event D hdense lam t ν μ hmap F hF hside
  filter_upwards [ho] with p hp
  intro a b hab x y hxy
  exact hp a b hab t x y hxy

/-- At all rational cuts the inserted coordinate equals both spatial side
limits, using `cesaro_supplied_signed_spatial_sides_ae_eq` and the actual-law
squeeze `cesaro_inserted_slope_spatial_eq_of_side_event`. -/
theorem cesaro_inserted_slope_rational_spatial_eq
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (D : Set ℝ) [Countable D] (hdense : Dense D) (lam : ℝ)
    (ν : Measure (ExtendedSpace HermiteSobolev.HDual D))
    (μ : Measure (ExtendedSpace HermiteSobolev.HDual (insert lam D)))
    (hmap : μ.map (fun p => (p.1, fun l : D =>
      p.2 ⟨l.1, subset_insert lam D l.2⟩)) = ν)
    (hν : is_cesaro_limit_law P BM D Z ν)
    (hμ : is_cesaro_limit_law P BM (insert lam D) Z μ)
    (F : ExtendedSpace HermiteSobolev.HDual D → SignedCocycle)
    (hF : is_dense_signed_extension ν F) :
    ∀ᵐ p ∂extendedProbability μ, ∀ (q : ℚ) (x y : ℝ), x ≤ y →
      ∀ sig : BusemannSign,
      extendedBusemann p ⟨lam, mem_insert lam D⟩ (((q : ℝ),x),((q : ℝ),y)) =
        F (p.1, fun l : D => p.2 ⟨l.1, subset_insert lam D l.2⟩)
          lam sig (((q : ℝ),x),((q : ℝ),y)) := by
  let : MeasurableSpace (ExtendedSpace HermiteSobolev.HDual D) := extendedSigma ν
  let : MeasurableSpace (ExtendedSpace HermiteSobolev.HDual (insert lam D)) := extendedSigma μ
  -- Each rational cut has its own full side-equality event.
  have hs (q : ℚ) := cesaro_supplied_signed_spatial_sides_ae_eq
    ι P W hW Z hZ BM hBM D hdense lam q ν hν F hF
  have he (q : ℚ) := cesaro_inserted_slope_spatial_eq_of_side_event
    ι P W hW Z hZ BM hBM D hdense lam q ν μ hmap hμ F hF (hs q)
  have hsa : ∀ᵐ p ∂extendedProbability μ, ∀ q : ℚ, ∀ x y : ℝ,
      F (p.1, fun l : D => p.2 ⟨l.1, subset_insert lam D l.2⟩)
        lam .minus (((q : ℝ),x),((q : ℝ),y)) =
      F (p.1, fun l : D => p.2 ⟨l.1, subset_insert lam D l.2⟩)
        lam .plus (((q : ℝ),x),((q : ℝ),y)) := by
    apply ae_all_iff.mpr
    intro q
    exact (completed_enlarged_slope_projection D lam ν μ hmap).quasiMeasurePreserving.ae (hs q)
  -- Countability provides one event, and the side equality handles both signs.
  filter_upwards [ae_all_iff.mpr he, hsa] with p hp hs'
  intro q x y hxy sig
  cases sig with
  | minus => exact hp q x y hxy
  | plus => exact (hp q x y hxy).trans (hs' q x y)

/-- The added coordinate of the joint Cesàro law equals both supplied signed
extensions at the fixed slope, by rational-cut spatial squeezing and the
anchored recovery identities `recovery_dense_integrable_ae` and
`supplied_signed_recovery_ae`. -/
theorem cesaro_added_slope_signed_identification
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (D : Set ℝ) [Countable D] (hdense : Dense D) (lam : ℝ)
    (ν : Measure (ExtendedSpace HermiteSobolev.HDual D))
    (μ : Measure (ExtendedSpace HermiteSobolev.HDual (insert lam D)))
    (hmap : μ.map (fun p => (p.1, fun l : D =>
      p.2 ⟨l.1, subset_insert lam D l.2⟩)) = ν)
    (hν : is_cesaro_limit_law P BM D Z ν)
    (hμ : is_cesaro_limit_law P BM (insert lam D) Z μ)
    (F : ExtendedSpace HermiteSobolev.HDual D → SignedCocycle)
    (hF : is_dense_signed_extension ν F) :
    ∀ᵐ p ∂extendedProbability μ, ∀ sig : BusemannSign,
      F (p.1, fun l : D => p.2 ⟨l.1, subset_insert lam D l.2⟩) lam sig =
        extendedBusemann p ⟨lam, mem_insert lam D⟩ := by
  classical
  let : Countable ↥(insert lam D) := ((Set.to_countable D).insert lam).to_subtype
  let : MeasurableSpace (ExtendedSpace HermiteSobolev.HDual D) := extendedSigma ν
  let : MeasurableSpace (ExtendedSpace HermiteSobolev.HDual (insert lam D)) := extendedSigma μ
  have hpull := (completed_enlarged_slope_projection D lam ν μ hmap).quasiMeasurePreserving
  have hs := cesaro_inserted_slope_rational_spatial_eq ι P W hW Z hZ BM hBM
    D hdense lam ν μ hmap hν hμ F hF
  have hr := recovery_dense_integrable_ae ι P W hW Z hZ BM hBM (insert lam D) μ hμ
  have hf := supplied_signed_recovery_ae ι P W hW Z hZ BM hBM D hdense ν hν F hF
  obtain ⟨U, hreadout, hkernel, _, S, hprob, hS, hweak⟩ := hμ
  let : IsProbabilityMeasure μ := hprob
  have ha := cesaro_limit_cocycle_completed_ae ι P BM (insert lam D)
    U hreadout hkernel μ S hS hweak
  -- Intersect the rational spatial, recovery, additivity and original-limit events.
  filter_upwards [hs, hr, hpull.ae hf, ha, hpull.ae hF] with p hsp hrec hfrecord hadd hlim
  intro sig
  let b := extendedBusemann p ⟨lam, mem_insert lam D⟩
  let f := F (p.1, fun l : D => p.2 ⟨l.1, subset_insert lam D l.2⟩) lam sig
  have hb : ∀ x y z, b (x,y) + b (y,z) = b (x,z) := (hadd _).1
  have hfadd : ∀ x y z, f (x,y) + f (y,z) = f (x,z) := by
    apply dense_signed_limit_additive D hdense _ lam sig f (hlim lam sig)
    intro a x y z
    exact (hadd ⟨a.1, subset_insert lam D a.2⟩).1 x y z
  ext ⟨⟨s,x⟩,⟨t,y⟩⟩
  obtain ⟨q, hq⟩ := exists_rat_lt (min s t)
  have hqs : (q : ℝ) < s := lt_of_lt_of_le hq (min_le_left _ _)
  have hqt : (q : ℝ) < t := lt_of_lt_of_le hq (min_le_right _ _)
  -- The rational-cut order gives the anchored profiles in both orientations.
  have hprofile (w : ℝ) : b (((q : ℝ),0),((q : ℝ),w)) =
      f (((q : ℝ),0),((q : ℝ),w)) := by
    by_cases hw : 0 ≤ w
    · exact hsp q 0 w hw sig
    · have he := hsp q w 0 (le_of_not_ge hw) sig
      have hb0 := hb ((q : ℝ),0) ((q : ℝ),0) ((q : ℝ),0)
      have hf0 := hfadd ((q : ℝ),0) ((q : ℝ),0) ((q : ℝ),0)
      have hb' := hb ((q : ℝ),0) ((q : ℝ),w) ((q : ℝ),0)
      have hf' := hfadd ((q : ℝ),0) ((q : ℝ),w) ((q : ℝ),0)
      change b (((q : ℝ),w),((q : ℝ),0)) = f (((q : ℝ),w),((q : ℝ),0)) at he
      linarith only [he, hb0, hf0, hb', hf']
  -- Equal profiles give equal recovery integrands and hence anchored values.
  have hanch (u v : ℝ) (hqu : (q : ℝ) < u) :
      b (((q : ℝ),0),(u,v)) = f (((q : ℝ),0),(u,v)) := by
    apply Real.exp_injective
    have he : signedRecoveryIntegrand (Z p.1) b q 0 q u v hqu =
        signedRecoveryIntegrand (Z p.1) f q 0 q u v hqu := by
      funext w
      simp only [signedRecoveryIntegrand, hprofile w]
    have hbr := (hrec ⟨lam, mem_insert lam D⟩ q q u 0 v hqu).2
    have hfr := (hfrecord lam sig q q 0 u v hqu).2
    change (∫ w, signedRecoveryIntegrand (Z p.1) b q 0 q u v hqu w) = _ at hbr
    change (∫ w, signedRecoveryIntegrand (Z p.1) f q 0 q u v hqu w) = _ at hfr
    rw [he] at hbr
    exact hbr.symm.trans hfr
  -- Additivity factors the arbitrary increment through the earlier cut.
  have h1 := hanch s x hqs
  have h2 := hanch t y hqt
  have h3 := hb ((q : ℝ),0) (s,x) (t,y)
  have h4 := hfadd ((q : ℝ),0) (s,x) (t,y)
  change f ((s,x),(t,y)) = b ((s,x),(t,y))
  linarith only [h1, h2, h3, h4]

end KPZErgodicity
end
