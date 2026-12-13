module

public import KPZErgodicity.Frozen.Main.BusemannCovariance.BusemannShearCovariance
public import KPZErgodicity.Frozen.Main.SignedCocycle.SignedCocycleSigma
public import HermiteSobolev.Frozen.Symmetry.ExistsUniqueL2Actions
public import HermiteSobolev.Frozen.Symmetry.ExistsUniqueTestActions
public import HermiteSobolev.Symmetry.DualActions
public import HermiteSobolev.Symmetry.NoiseCovariance

@[expose] public section

namespace KPZErgodicity
open MeasureTheory ProbabilityTheory

/-- Shear preserves the joint law of the signed Busemann cocycle (`thm:bcov`). -/
theorem busemann_shear_joint_law_provider
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (B : HermiteSobolev.HDual → SignedCocycle)
    (hB : is_original_noise_busemann P.1 W Z B) (r c : ℝ) :
    @IdentDistrib _ _ SignedCocycle
      (HermiteSobolev.completedSigma P.1) (HermiteSobolev.completedSigma P.1)
      signedCocycleSigma (fun ω => signedCocycleShear r c (B ω)) B
      (HermiteSobolev.completedMeasure P.1) (HermiteSobolev.completedMeasure P.1) := by
  -- Choose the actions and pass the preserving dual shear to the completion.
  obtain ⟨u, hu, _⟩ := HermiteSobolev.exists_unique_l2_actions
  let U : HermiteSobolev.L2Actions := ⟨u, hu⟩
  obtain ⟨a, ha, _⟩ := HermiteSobolev.exists_unique_test_actions ι U
  let R : HermiteSobolev.TestActions ι U := ⟨a, ha⟩
  let : IsProbabilityMeasure P.1 := P.property.1
  obtain ⟨G, hG, _⟩ := HermiteSobolev.TestActions.exists_unique_dualAutomorphisms ι U R
  have hp := HermiteSobolev.generated_dual_group_measurePreserving
    ι U R P G hG _ (Subgroup.subset_closure ⟨HermiteSobolev.Symmetry.shear r c, rfl⟩)
  have hcoe : (G (.shear r c) : HermiteSobolev.HDual → HermiteSobolev.HDual) =
      HermiteSobolev.dualSymmetry R (.shear r c) :=
    congrArg (fun T : HermiteSobolev.HDual →L[ℝ] HermiteSobolev.HDual =>
      (T : HermiteSobolev.HDual → HermiteSobolev.HDual)) (hG (.shear r c))
  change MeasurePreserving (G (.shear r c) : HermiteSobolev.HDual → HermiteSobolev.HDual)
    P.1 P.1 at hp
  rw [hcoe] at hp
  have hmp := hp.completion_self
  let : MeasurableSpace HermiteSobolev.HDual := HermiteSobolev.completedSigma P.1
  let : MeasurableSpace SignedCocycle := signedCocycleSigma
  let : IsProbabilityMeasure (HermiteSobolev.completedMeasure P.1) :=
    ⟨measure_univ (μ := P.1)⟩
  -- Each generating evaluation is continuous precomposition and fixed subtraction.
  have hshear : Measurable (signedCocycleShear r c) := by
    apply Measurable.of_comap_le
    change (signedCocycleSigma.comap (signedCocycleShear r c)) ≤ signedCocycleSigma
    simp only [signedCocycleSigma, MeasurableSpace.comap_iSup]
    refine iSup_le fun lam => iSup_le fun sig => ?_
    have hev : @Measurable _ _ signedCocycleSigma (borel ContinuousCocycle)
        (fun b : SignedCocycle => b (lam+c) sig) :=
      Measurable.of_comap_le (le_iSup_of_le (lam+c) (le_iSup_of_le sig le_rfl))
    let Q : C((ℝ × ℝ) × (ℝ × ℝ), (ℝ × ℝ) × (ℝ × ℝ)) :=
      ⟨fun q => ((q.1.1, q.1.2-c*(q.1.1-r)),
        (q.2.1, q.2.2-c*(q.2.1-r))), by fun_prop⟩
    let K : ContinuousCocycle :=
      ⟨fun q => c*(q.2.2-q.1.2) - c^2/2*(q.2.1-q.1.1), by fun_prop⟩
    rw [MeasurableSpace.comap_comp]
    exact (((ContinuousMap.continuous_precomp Q).sub (continuous_const (y := K))).measurable.comp hev).comap_le
  have hf : Measurable (fun ω => signedCocycleShear r c (B ω)) := hshear.comp hB.1
  -- The covariance supplies one event shared by every parameter and endpoint.
  have hcov : ∃ E : Set HermiteSobolev.HDual,
      @MeasurableSet _ (HermiteSobolev.completedSigma P.1) E ∧
      HermiteSobolev.completedMeasure P.1 E = 1 ∧
      ∀ (s x t y lam : ℝ) (sig : BusemannSign) (ω : HermiteSobolev.HDual), ω ∈ E →
        signedCocycleShear r c (B (HermiteSobolev.dualSymmetry R (.shear r c) ω))
          lam sig ((s,x),(t,y)) = B ω lam sig ((s,x),(t,y)) :=
    busemann_shear_covariance ι U R P W hW hrecall Z hZ B hB r c
  obtain ⟨E, hE, hmass, hcov⟩ := hcov
  have heq : (fun ω => signedCocycleShear r c
      (B (HermiteSobolev.dualSymmetry R (.shear r c) ω))) =ᵐ[
        HermiteSobolev.completedMeasure P.1] B := by
    filter_upwards [(mem_ae_iff_prob_eq_one hE).mpr hmass] with ω hω
    funext lam sig
    apply ContinuousMap.ext
    intro q
    exact hcov q.1.1 q.1.2 q.2.1 q.2.2 lam sig ω hω
  -- Transfer the law through the completed-measure-preserving dual shear.
  have hid : IdentDistrib
      (fun ω => signedCocycleShear r c (B (HermiteSobolev.dualSymmetry R (.shear r c) ω)))
      (fun ω => signedCocycleShear r c (B ω))
      (HermiteSobolev.completedMeasure P.1) (HermiteSobolev.completedMeasure P.1) := by
    refine ⟨(hf.comp hmp.measurable).aemeasurable, hf.aemeasurable, ?_⟩
    exact (Measure.map_map hf hmp.measurable).symm.trans
      (congrArg (Measure.map (fun ω => signedCocycleShear r c (B ω))) hmp.map_eq)
  exact hid.symm.trans (IdentDistrib.of_ae_eq hid.aemeasurable_fst heq)

end KPZErgodicity

end
