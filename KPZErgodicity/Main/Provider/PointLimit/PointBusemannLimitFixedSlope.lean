module

public import KPZErgodicity.Main.GreenReconstruction.OriginalBusemannPointTransfer
public import KPZErgodicity.Frozen.Main.PointLimit.IsPointBusemannLimit
public import KPZErgodicity.Frozen.Main.Busemann.ExceptionalSlopes

@[expose] public section

namespace KPZErgodicity

open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal

/-- The original-noise point limit at a fixed slope in `cor:Busp2p`. -/
theorem point_busemann_limit_fixed_slope_provider
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (B : HermiteSobolev.HDual → SignedCocycle)
    (hB : is_original_noise_busemann P.1 W Z B) (lam : ℝ) :
    ∃ E : Set HermiteSobolev.HDual,
      @MeasurableSet _ (HermiteSobolev.completedSigma P.1) E ∧
      HermiteSobolev.completedMeasure P.1 E = 1 ∧
      ∀ ω ∈ E, ∃ hlam : lam ∈ equalSignDomain (B ω),
        is_point_busemann_limit (Z ω) (B ω) ⟨lam,hlam⟩ :=
by
  classical
  let : Countable rationalBusemannSlopes :=
    (Set.countable_range (fun q : ℚ => (q : ℝ))).to_subtype
  have hdense : Dense rationalBusemannSlopes := Rat.denseRange_cast
  obtain ⟨BM, hBMprob, ν, hν, F, hBM, hces, hbase, hF, hequal, heq⟩ :=
    original_busemann_point_extension ι P W hW hrecall Z hZ B hB
  let : IsProbabilityMeasure BM := hBMprob
  let : IsProbabilityMeasure ν := hν
  let : MeasurableSpace (ExtendedSpace HermiteSobolev.HDual rationalBusemannSlopes) := extendedSigma ν
  let : IsProbabilityMeasure (extendedProbability ν) :=
    ⟨(Measure.completion_apply ν Set.univ).trans measure_univ⟩
  -- Intersect the point event with sign agreement at this slope only.
  obtain ⟨E, hEm, hEone, hpoint⟩ :=
    extended_point_ratio_limit ι P W hW hrecall Z hZ BM hBM _ hdense ν hces F hF
  have hEae : ∀ᵐ p ∂extendedProbability ν, p ∈ E := (mem_ae_iff_prob_eq_one hEm).2 hEone
  have hjoint : ∀ᵐ p ∂extendedProbability ν,
      p ∈ E ∧ lam ∈ equalSignDomain (F p) ∧ F p = B (extendedBase p) := by
    filter_upwards [hEae, hequal lam, heq] with p hp hs hr
    exact ⟨hp, hs, hr⟩
  -- Descend the joint event and extract a measurable full subset.
  have hdesc := exists_fiber_witness_ae ν P.1 hbase _ hjoint
  let : MeasurableSpace HermiteSobolev.HDual := HermiteSobolev.completedSigma P.1
  let : IsProbabilityMeasure P.1 := P.property.1
  let : IsProbabilityMeasure (HermiteSobolev.completedMeasure P.1) := ⟨measure_univ (μ := P.1)⟩
  obtain ⟨N, hNsub, hNm, hN⟩ := exists_measurable_superset_of_null (ae_iff.mp hdesc)
  refine ⟨Nᶜ, hNm.compl, (prob_compl_eq_one_iff hNm).mpr hN, ?_⟩
  intro ω hω
  have hw := Classical.byContradiction (fun hn => hω (hNsub hn))
  obtain ⟨c, hc, hs, he⟩ := hw
  have hn : lam ∉ extendedExceptionalSlopes (F (ω, c)) := by
    intro hex
    obtain ⟨s, x, t, y, hne⟩ := hex
    exact hne (congrArg (fun f : ContinuousCocycle => f ((s, x), (t, y))) hs)
  have hp := hpoint (ω, c) hc lam hn
  change F (ω, c) = B ω at he
  rw [he] at hp
  exact hp

end KPZErgodicity
end
