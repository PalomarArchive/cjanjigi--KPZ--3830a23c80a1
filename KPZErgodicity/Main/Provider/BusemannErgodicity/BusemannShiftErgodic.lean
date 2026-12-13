module

public import KPZErgodicity.Main.Provider.BusemannErgodicity.BusemannTotallyErgodic
public import KPZErgodicity.Main.Provider.BusemannCovariance.BusemannShiftJointLaw

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter Set

/-- Each nonzero signed Busemann shift is ergodic (`thm:tot-erg`), by
`busemann_totally_ergodic_provider` and `busemann_shift_joint_law_provider`. -/
theorem busemann_shift_ergodic_provider
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (B : HermiteSobolev.HDual → SignedCocycle)
    (hB : is_original_noise_busemann P.1 W Z B)
    (r z : ℝ) (hrz : (r,z) ≠ (0,0)) :
    @Ergodic SignedCocycle signedCocycleSigma (signedCocycleShift r z)
      (busemannLaw P.1 B) := by
  let : MeasurableSpace HermiteSobolev.HDual := HermiteSobolev.completedSigma P.1
  let : MeasurableSpace SignedCocycle := signedCocycleSigma
  let : IsProbabilityMeasure P.1 := P.property.1
  let : IsProbabilityMeasure (HermiteSobolev.completedMeasure P.1) :=
    ⟨measure_univ (μ := P.1)⟩
  -- Every generating evaluation is continuous precomposition by the endpoint shift.
  have hshift : Measurable (signedCocycleShift r z) := by
    apply Measurable.of_comap_le
    change (signedCocycleSigma.comap (signedCocycleShift r z)) ≤ signedCocycleSigma
    simp only [signedCocycleSigma, MeasurableSpace.comap_iSup]
    refine iSup_le fun lam => iSup_le fun sig => ?_
    have hev : @Measurable _ _ signedCocycleSigma (borel ContinuousCocycle)
        (fun b : SignedCocycle => b lam sig) :=
      Measurable.of_comap_le (le_iSup_of_le lam (le_iSup_of_le sig le_rfl))
    let Q : C((ℝ × ℝ) × (ℝ × ℝ), (ℝ × ℝ) × (ℝ × ℝ)) :=
      ⟨fun q => ((q.1.1+r, q.1.2+z), (q.2.1+r, q.2.2+z)), by fun_prop⟩
    rw [MeasurableSpace.comap_comp]
    exact ((ContinuousMap.continuous_precomp Q).measurable.comp hev).comap_le
  -- The completed pushforward is a probability measure.
  let : IsProbabilityMeasure (busemannLaw P.1 B) := by
    change IsProbabilityMeasure (Measure.map B (HermiteSobolev.completedMeasure P.1))
    refine ⟨?_⟩
    rw [Measure.map_apply hB.1 MeasurableSet.univ]
    simp
  -- The joint law and composition of pushforwards give measure preservation.
  have hjoint := busemann_shift_joint_law_provider ι P W hW hrecall Z hZ B hB r z
  have hpres : MeasurePreserving (signedCocycleShift r z) (busemannLaw P.1 B)
      (busemannLaw P.1 B) := by
    refine ⟨hshift, ?_⟩
    change (Measure.map B (HermiteSobolev.completedMeasure P.1)).map
      (signedCocycleShift r z) = Measure.map B (HermiteSobolev.completedMeasure P.1)
    rw [Measure.map_map hshift hB.1]
    exact hjoint.map_eq
  refine { hpres with aeconst_set := ?_ }
  intro A hA hinv
  -- The accepted zero-one law applies to the same preimage convention.
  rcases busemann_totally_ergodic_provider ι P W hW hrecall Z hZ B hB r z hrz A hA hinv with h | h
  · apply eventuallyEmptyOrUniv_iff'.2
    left
    simpa using h
  · apply eventuallyEmptyOrUniv_iff'.2
    right
    simpa using ((prob_compl_eq_zero_iff hA).2 h)

end KPZErgodicity

end
