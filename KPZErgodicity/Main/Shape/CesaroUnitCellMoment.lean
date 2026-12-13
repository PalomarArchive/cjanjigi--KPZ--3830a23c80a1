module

public import KPZErgodicity.Main.Shape.CesaroDenseTemporalMoments
public import KPZErgodicity.Main.Shape.BrownianStartCellAbsHeight

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace KPZErgodicity

/-- The compact time-space cell used for the KE39 and KE40 readout. -/
abbrev CesaroUnitCell := Set.Icc (0 : ℝ) 1 × Set.Icc (-1 : ℝ) 1

/-- The continuous cocycle readout on the unit cell, based at the origin (KE39, KE40). -/
def cesaroUnitCellReadout (a : FutureGreenCocycle 0) : C(CesaroUnitCell, ℝ) :=
  ⟨fun q => a.2 ((⟨0, le_rfl⟩, 0), (⟨q.1.1, q.1.2.1⟩, q.2.1)), by
    apply a.2.continuous.comp
    fun_prop⟩

private theorem continuous_cesaroUnitCellReadout : Continuous cesaroUnitCellReadout := by
  let : LocallyCompactSpace (Set.Ici (0 : ℝ)) := isClosed_Ici.locallyCompactSpace
  -- Joint evaluation is continuous on the future-time domain.
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun z : FutureGreenCocycle 0 × CesaroUnitCell =>
    z.1.2 ((⟨0, le_rfl⟩, 0), (⟨z.2.1.1, z.2.1.2.1⟩, z.2.2.1)))
  exact continuous_eval.comp ((continuous_snd.comp continuous_fst).prodMk (by fun_prop))

/-- The unit-cell supremum of the absolute cocycle readout (KE39, KE40). -/
noncomputable def cesaroUnitCellSup {Ω : Type*} {D : Set ℝ}
    (p : ExtendedSpace Ω D) (lam : D) : ℝ :=
  ‖cesaroUnitCellReadout ((⟨fun _ => 0, continuous_const⟩),
    (extendedFutureRestriction D 0 p).2 lam)‖

/-- The compact-map norm is the literal unit-cell supremum by
`ContinuousMap.norm_eq_iSup_norm` (KE39, KE40). -/
theorem cesaroUnitCellSup_eq_sSup {Ω : Type*} {D : Set ℝ}
    (p : ExtendedSpace Ω D) (lam : D) :
    cesaroUnitCellSup p lam = sSup {r : ℝ | ∃ t x : ℝ,
      0 ≤ t ∧ t ≤ 1 ∧ |x| ≤ 1 ∧
      r = |extendedBusemann p lam ((0, 0), (t, x))|} := by
  -- Match the compact-cell parameters with the displayed inequalities.
  rw [cesaroUnitCellSup, ContinuousMap.norm_eq_iSup_norm, iSup]
  apply congrArg sSup
  ext r
  constructor
  · rintro ⟨q, rfl⟩
    refine ⟨q.1.1, q.2.1, q.1.2.1, q.1.2.2, ?_, ?_⟩
    · exact abs_le.mpr ⟨q.2.2.1, q.2.2.2⟩
    · rfl
  · rintro ⟨t, x, ht, ht1, hx, rfl⟩
    refine ⟨(⟨t, ht, ht1⟩, ⟨x, (abs_le.mp hx).1, (abs_le.mp hx).2⟩), ?_⟩
    rfl

/-- The unit-cell readout is measurable for the completed extended law (KE39, KE40),
using the continuous cocycle evaluation in extendedFutureRestriction. -/
theorem measurable_cesaroUnitCellSup
    {Ω : Type*} [MeasurableSpace Ω] {D : Set ℝ}
    (ν : Measure (ExtendedSpace Ω D)) (lam : D) :
    @Measurable (ExtendedSpace Ω D) ℝ (extendedSigma ν) _
      (fun p => cesaroUnitCellSup p lam) := by
  let : LocallyCompactSpace (Set.Ici (0 : ℝ)) := isClosed_Ici.locallyCompactSpace
  -- First establish measurability for the original product sigma algebra.
  have hr : Measurable (fun p : ExtendedSpace Ω D =>
      (extendedFutureRestriction D 0 p).2 lam) := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro q
    change Measurable (fun p : ExtendedSpace Ω D =>
      p.2 lam ((q.1.1.1, q.1.2), (q.2.1.1, q.2.2)))
    exact (ContinuousMap.measurable_eval _).comp ((measurable_pi_apply lam).comp measurable_snd)
  have hm : Measurable (fun p : ExtendedSpace Ω D => cesaroUnitCellSup p lam) :=
    continuous_cesaroUnitCellReadout.norm.measurable.comp (measurable_const.prodMk hr)
  -- Every originally measurable set remains measurable after completion.
  exact hm.nullMeasurable.measurable'

/-- The unit-cell readout has a fourth moment under the completed Cesaro law,
using `cesaro_limit_map_futurePair` and `brownianStartCell_abs_height_memLp` (KE39, KE40). -/
theorem cesaro_dense_unit_cell_memLp_four
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (D : Set ℝ) [Countable D] (ν : Measure (ExtendedSpace HermiteSobolev.HDual D))
    (hconstructed : is_cesaro_limit_law P BM D Z ν) (lam : D) :
    @MemLp (ExtendedSpace HermiteSobolev.HDual D) ℝ (extendedSigma ν) _ _
      (fun p => cesaroUnitCellSup p lam) 4 (extendedProbability ν) := by
  obtain ⟨U, hreadout, hkernel, hU, S, hν, hS, hweak⟩ := hconstructed
  let : IsProbabilityMeasure ν := hν
  let : IsProbabilityMeasure P.1 := P.property.1
  let : PolishSpace HermiteSobolev.HDual := HermiteSobolev.polishSpace_HDual
  let : LocallyCompactSpace (Set.Ici (0 : ℝ)) := isClosed_Ici.locallyCompactSpace
  -- Use the measurable Brownian-start choice, identified by uniqueness.
  obtain ⟨V, hVm, hV⟩ := exists_measurable_brownian_start_family_provider P.1 W hW Z hZ BM hBM
  have hVm0 : Measurable (V (0, lam)) := hVm.comp (measurable_const.prodMk measurable_id)
  have heq : U (0, lam) =ᵐ[P.1.prod BM] V (0, lam) := by
    filter_upwards [hU 0 lam, hV 0 lam,
      brownian_start_solution_existsUnique_provider P.1 W hW Z hZ BM hBM] with p hp hq hu
    exact (hu 0 lam).unique hp hq
  obtain ⟨G, _, hGn, hGp, hG⟩ :=
    brownianStartCell_abs_height_memLp P.1 W hW Z hZ BM hBM lam (V (0, lam)) (hV 0 lam)
  -- Read the norm of the entire continuous cell from the future pair.
  let E : FutureGreenCocycle 0 → ℝ := fun a => ‖cesaroUnitCellReadout a‖
  have hE : Measurable E := continuous_cesaroUnitCellReadout.norm.measurable
  have hg : Measurable (fun ω => brownianFutureGreen (Z ω) 0) :=
    (measurable_futureGreen_noiseSigma P.1 W Z hZ 0).mono
      (GreensCDRP.noiseSigma_le P.1 W hW.1 _ _ _) le_rfl
  have hrestrict : Measurable (fun p : ExtendedSpace HermiteSobolev.HDual D =>
      (extendedFutureRestriction D 0 p).2 lam) := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro q
    change Measurable (fun p : ExtendedSpace HermiteSobolev.HDual D =>
      p.2 lam ((q.1.1.1, q.1.2), (q.2.1.1, q.2.2)))
    exact (ContinuousMap.measurable_eval _).comp ((measurable_pi_apply lam).comp measurable_snd)
  have hp : Measurable (extendedFuturePair Z 0 lam) :=
    (hg.comp measurable_fst).prodMk hrestrict
  have hf : AEMeasurable (fun p : BrownianStartSample HermiteSobolev.HDual =>
      (brownianFutureGreen (Z p.1) 0, finiteStartIncrements 0 0 le_rfl (U (0, lam) p))) (P.1.prod BM) := by
    have hv : Measurable (fun p : BrownianStartSample HermiteSobolev.HDual =>
        (brownianFutureGreen (Z p.1) 0, finiteStartIncrements 0 0 le_rfl (V (0, lam) p))) := by
      apply (hg.comp measurable_fst).prodMk
      apply ContinuousMap.measurable_iff_eval.mpr
      intro q
      change Measurable (fun p => Real.log (brownianStartValue 0 (V (0, lam) p) q.2.1 (le_rfl.trans q.2.1.2) q.2.2) -
        Real.log (brownianStartValue 0 (V (0, lam) p) q.1.1 (le_rfl.trans q.1.1.2) q.1.2))
      exact (measurable_brownian_start_log_value _ hVm0 _ _ _ _).sub
        (measurable_brownian_start_log_value _ hVm0 _ _ _ _)
    apply hv.aemeasurable.congr
    filter_upwards [heq] with p hp
    rw [hp]
  have hlaw : IdentDistrib (extendedFuturePair Z 0 lam)
      (fun p : BrownianStartSample HermiteSobolev.HDual =>
        (brownianFutureGreen (Z p.1) 0, finiteStartIncrements 0 0 le_rfl (U (0, lam) p))) ν (P.1.prod BM) :=
    ⟨hp.aemeasurable, hf, cesaro_limit_map_futurePair ι P W hW Z hZ BM hBM D 0 U (hU)
      (hreadout 0) (hkernel 0) ν S hS (hweak 0) lam⟩
  have hread := hlaw.comp hE
  have hb := (PathLaws.isTwoSidedBrownianReal_iff_drift_one_zero_provider BM (fun B => B)).mpr hBM
  -- The initial logarithm vanishes because the Brownian path starts at zero.
  have hzero : ∀ᵐ p ∂P.1.prod BM, p.2 0 = 0 :=
    (Measure.quasiMeasurePreserving_snd (μ := P.1) (ν := BM)).ae hb.aemeasurable_and_zero_provider.2
  -- The initial logarithm is zero and the cell envelope bounds every readout.
  have hbound : ∀ᵐ p ∂P.1.prod BM, ‖E
      (brownianFutureGreen (Z p.1) 0, finiteStartIncrements 0 0 le_rfl (U (0, lam) p))‖ ≤ G p := by
    filter_upwards [heq, hV 0 lam, hzero, hG] with p hp hv hz hcell
    have hinit : brownianStartValue 0 (V (0, lam) p) 0 le_rfl 0 = 1 := by
      simp only [brownianStartValue, sub_self]
      rw [hv.1 0]
      change Real.exp (p.2 0 + (lam : ℝ) * 0) = 1
      rw [hz]
      simp
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    apply (ContinuousMap.norm_le _ (hGn p)).2
    intro q
    simpa only [E, cesaroUnitCellReadout, finiteStartIncrements, ContinuousMap.coe_mk,
      hp, hinit, Real.log_one, sub_zero, Real.norm_eq_abs] using
      hcell q.1.1 q.2.1 q.1.2.1 q.1.2.2 (abs_le.mpr ⟨q.2.2.1, q.2.2.2⟩)
  have hmoment := hGp.mono' hread.aemeasurable_snd.aestronglyMeasurable hbound
  -- Completion preserves the law of the measurable cell readout.
  have hc := identDistrib_completion_source ν (IdentDistrib.refl hread.aemeasurable_fst)
  have hmap := (map_completion_of_aemeasurable ν hread.aemeasurable_fst).trans hread.map_eq
  have hmeas := hread.aemeasurable_snd
  let : MeasurableSpace (ExtendedSpace HermiteSobolev.HDual D) := extendedSigma ν
  have hcomplete : IdentDistrib (E ∘ extendedFuturePair Z 0 lam)
      (E ∘ fun p : BrownianStartSample HermiteSobolev.HDual =>
        (brownianFutureGreen (Z p.1) 0, finiteStartIncrements 0 0 le_rfl (U (0, lam) p)))
      (extendedProbability ν) (P.1.prod BM) := ⟨hc.aemeasurable_fst, hmeas, hmap⟩
  exact hcomplete.memLp_iff.mpr hmoment


end KPZErgodicity

end
