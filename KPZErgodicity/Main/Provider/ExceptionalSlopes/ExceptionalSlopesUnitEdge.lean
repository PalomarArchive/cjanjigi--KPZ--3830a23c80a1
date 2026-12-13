module

public import KPZErgodicity.Main.Provider.ExceptionalSlopes.ExceptionalSlopesDetection
public import KPZErgodicity.Main.GreenReconstruction.BusemannPathEvent
public import KPZErgodicity.Frozen.Main.ExceptionalSlopes.ExceptionalUnitEdgeSlopes

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter
open scoped Topology ENNReal

/-- The simultaneous unit-edge characterization follows from
`exceptional_slopes_detection_provider` and `original_busemann_path_event`. -/
theorem exceptional_slopes_unit_edge_provider
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (B : HermiteSobolev.HDual → SignedCocycle)
    (hB : is_original_noise_busemann P.1 W Z B) :
    ∃ E : Set HermiteSobolev.HDual,
      @MeasurableSet _ (HermiteSobolev.completedSigma P.1) E ∧
      HermiteSobolev.completedMeasure P.1 E = 1 ∧
      ∀ ω ∈ E, exceptionalSlopes (B ω) = exceptionalUnitEdgeSlopes (B ω) := by
  classical
  let : IsProbabilityMeasure P.1 := P.property.1
  -- Intersect the completed measurable full detection and path events.
  obtain ⟨D, hDm, hD, hdetect⟩ :=
    exceptional_slopes_detection_provider ι P W hW hrecall Z hZ B hB
  obtain ⟨S, hSm, hS, hpath⟩ := original_busemann_path_event P.1 W hW Z hZ B hB
  let : MeasurableSpace HermiteSobolev.HDual := HermiteSobolev.completedSigma P.1
  let : IsProbabilityMeasure (HermiteSobolev.completedMeasure P.1) := ⟨measure_univ (μ := P.1)⟩
  have hd : ∀ᵐ ω ∂HermiteSobolev.completedMeasure P.1, ω ∈ D :=
    ae_iff.mpr ((prob_compl_eq_zero_iff hDm).mpr hD)
  have hs : ∀ᵐ ω ∂HermiteSobolev.completedMeasure P.1, ω ∈ S :=
    ae_iff.mpr ((prob_compl_eq_zero_iff hSm).mpr hS)
  have hall := hd.and hs
  obtain ⟨N, hN, hmN, hnull⟩ := exists_measurable_superset_of_null (ae_iff.mp hall)
  refine ⟨Nᶜ, hmN.compl, (prob_compl_eq_one_iff hmN).mpr hnull, ?_⟩
  intro ω hω
  have hw := not_not.mp (fun hn => hω (hN hn))
  -- Detection at the forward unit edge identifies exceptional slopes with inequality.
  have hedge := (hdetect ω hw.1 ⟨1, by norm_num⟩).1.trans
    (hdetect ω hw.1 ⟨1, by norm_num⟩).2
  -- Spatial monotonicity gives the orientation simultaneously for every slope.
  have horder (lam : ℝ) : B ω lam .minus ((0, 0), (0, 1)) ≤
      B ω lam .plus ((0, 0), (0, 1)) :=
    ((hpath ω hw.2).2.1 0 0 1 lam (lam + 1) (by norm_num) (by linarith)).1
  -- An ordered pair is unequal precisely when the inequality is strict.
  ext lam
  rw [hedge]
  change (B ω lam .minus ((0, 0), (0, 1)) ≠ B ω lam .plus ((0, 0), (0, 1))) ↔
    B ω lam .minus ((0, 0), (0, 1)) < B ω lam .plus ((0, 0), (0, 1))
  exact ⟨fun h => lt_of_le_of_ne (horder lam) h, ne_of_lt⟩

end KPZErgodicity
end
