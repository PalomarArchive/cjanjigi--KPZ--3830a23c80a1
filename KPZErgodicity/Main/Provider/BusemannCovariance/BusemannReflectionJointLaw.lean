module

public import KPZErgodicity.Frozen.Main.BusemannCovariance.BusemannReflectionCovariance
public import KPZErgodicity.Frozen.Main.SignedCocycle.SignedCocycleSigma
public import HermiteSobolev.Frozen.Symmetry.ExistsUniqueL2Actions
public import HermiteSobolev.Frozen.Symmetry.ExistsUniqueTestActions
public import HermiteSobolev.Symmetry.DualActions
public import HermiteSobolev.Symmetry.NoiseCovariance

@[expose] public section

namespace KPZErgodicity
open MeasureTheory ProbabilityTheory

/-- Spatial reflection preserves the joint law of the entire signed CDRP Busemann
cocycle, including both signs and all real parameters (`thm:bcov`). -/
theorem busemann_reflection_joint_law_provider
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (B : HermiteSobolev.HDual → SignedCocycle)
    (hB : is_original_noise_busemann P.1 W Z B) :
    @IdentDistrib _ _ SignedCocycle
      (HermiteSobolev.completedSigma P.1) (HermiteSobolev.completedSigma P.1)
      signedCocycleSigma (fun ω => signedCocycleReflection (B ω)) B
      (HermiteSobolev.completedMeasure P.1) (HermiteSobolev.completedMeasure P.1) :=
by
  -- Choose the actions and obtain completed-measure invariance.
  obtain ⟨u, hu, _⟩ := HermiteSobolev.exists_unique_l2_actions
  let U : HermiteSobolev.L2Actions := ⟨u, hu⟩
  obtain ⟨r, hr, _⟩ := HermiteSobolev.exists_unique_test_actions ι U
  let R : HermiteSobolev.TestActions ι U := ⟨r, hr⟩
  let : IsProbabilityMeasure P.1 := P.property.1
  obtain ⟨G, hG, _⟩ := HermiteSobolev.TestActions.exists_unique_dualAutomorphisms ι U R
  have hp := HermiteSobolev.generated_dual_group_measurePreserving
    ι U R P G hG _ (Subgroup.subset_closure ⟨HermiteSobolev.Symmetry.spaceReflection, rfl⟩)
  have hcoe : (G .spaceReflection : HermiteSobolev.HDual → HermiteSobolev.HDual) =
      HermiteSobolev.dualSymmetry R .spaceReflection :=
    congrArg (fun T : HermiteSobolev.HDual →L[ℝ] HermiteSobolev.HDual =>
      (T : HermiteSobolev.HDual → HermiteSobolev.HDual)) (hG .spaceReflection)
  change MeasurePreserving (G .spaceReflection : HermiteSobolev.HDual → HermiteSobolev.HDual)
    P.1 P.1 at hp
  rw [hcoe] at hp
  have hmp := hp.completion_self
  let : MeasurableSpace HermiteSobolev.HDual := HermiteSobolev.completedSigma P.1
  let : MeasurableSpace SignedCocycle := signedCocycleSigma
  let : IsProbabilityMeasure (HermiteSobolev.completedMeasure P.1) :=
    ⟨measure_univ (μ := P.1)⟩
  -- Generating evaluations transform by continuous precomposition.
  have hreflection : Measurable signedCocycleReflection := by
    apply Measurable.of_comap_le
    change (signedCocycleSigma.comap signedCocycleReflection) ≤ signedCocycleSigma
    simp only [signedCocycleSigma, MeasurableSpace.comap_iSup]
    refine iSup_le fun lam => iSup_le fun sig => ?_
    have hev : @Measurable _ _ signedCocycleSigma (borel ContinuousCocycle)
        (fun b : SignedCocycle => b (-lam) (busemannSignSwap sig)) :=
      Measurable.of_comap_le (le_iSup_of_le (-lam)
        (le_iSup_of_le (busemannSignSwap sig) le_rfl))
    let Q : C((ℝ × ℝ) × (ℝ × ℝ), (ℝ × ℝ) × (ℝ × ℝ)) :=
      ⟨fun q => ((q.1.1, -q.1.2), (q.2.1, -q.2.2)), by fun_prop⟩
    rw [MeasurableSpace.comap_comp]
    exact ((ContinuousMap.continuous_precomp Q).measurable.comp hev).comap_le
  have hf : Measurable (fun ω => signedCocycleReflection (B ω)) :=
    hreflection.comp hB.1
  -- The common event gives equality of functions and continuous maps.
  obtain ⟨E, hE, hmass, hcov⟩ := busemann_reflection_covariance
    ι U R P W hW hrecall Z hZ B hB
  have heq : (fun ω => signedCocycleReflection
      (B (HermiteSobolev.dualSymmetry R .spaceReflection ω))) =ᵐ[
        HermiteSobolev.completedMeasure P.1] B := by
    filter_upwards [(mem_ae_iff_prob_eq_one hE).mpr hmass] with ω hω
    funext lam sig
    apply ContinuousMap.ext
    intro q
    exact hcov q.1.1 q.1.2 q.2.1 q.2.2 lam sig ω hω
  -- Transfer through the preserving reflection on the completed space.
  have hid : IdentDistrib
      (fun ω => signedCocycleReflection (B (HermiteSobolev.dualSymmetry R .spaceReflection ω)))
      (fun ω => signedCocycleReflection (B ω))
      (HermiteSobolev.completedMeasure P.1) (HermiteSobolev.completedMeasure P.1) := by
    refine ⟨(hf.comp hmp.measurable).aemeasurable, hf.aemeasurable, ?_⟩
    exact (Measure.map_map hf hmp.measurable).symm.trans
      (congrArg (Measure.map (fun ω => signedCocycleReflection (B ω))) hmp.map_eq)
  exact hid.symm.trans (IdentDistrib.of_ae_eq hid.aemeasurable_fst heq)

end KPZErgodicity

end
