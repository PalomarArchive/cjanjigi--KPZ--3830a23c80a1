module

public import KPZErgodicity.Main.GreenReconstruction.OriginalBusemannPointTransfer
public import KPZErgodicity.Frozen.Main.PointLimit.IsPointBusemannLimit
public import KPZErgodicity.Frozen.Main.Busemann.ExceptionalSlopes

@[expose] public section

namespace KPZErgodicity

open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal

/-- The original-noise cone bounds and point limits of `thm:buslim` and `eq:buslim`. -/
theorem point_busemann_limits_provider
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
      HermiteSobolev.completedMeasure P.1 E = 1 ∧ ∀ ω ∈ E,
      (∀ lam C eps tau : ℝ, 0 < C → 0 < eps → 0 < tau →
        ∃ R delta : ℝ, R < 0 ∧ 0 < delta ∧
          ∀ r : ℝ, r ≤ R → ∀ z : ℝ, |z / r + lam| < delta →
            ∀ q ∈ recoveryEndpointCompact C tau, ∃ ratio upper lower : ℝ,
              is_point_source_ratio (Z ω) r z q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 ratio ∧
              is_flank_recovery_sum (Z ω) (B ω lam .plus) (B ω lam .minus) q upper ∧
              is_flank_recovery_sum (Z ω) (B ω lam .minus) (B ω lam .plus) q lower ∧
              ratio ≤ (1 + eps) ^ 2 * upper ∧
              (1 + eps) ^ (-3 : ℤ) * lower ≤ ratio) ∧
      ∀ lam : ℝ, lam ∉ exceptionalSlopes (B ω) →
        ∃ hlam : lam ∈ equalSignDomain (B ω),
          is_point_busemann_limit (Z ω) (B ω) ⟨lam,hlam⟩ :=
by
  classical
  let : Countable rationalBusemannSlopes :=
    (Set.countable_range (fun q : ℚ => (q : ℝ))).to_subtype
  have hdense : Dense rationalBusemannSlopes := Rat.denseRange_cast
  obtain ⟨BM, hBMprob, ν, hν, F, hBM, hces, hbase, hF, _, heq⟩ :=
    original_busemann_point_extension ι P W hW hrecall Z hZ B hB
  let : IsProbabilityMeasure BM := hBMprob
  let : IsProbabilityMeasure ν := hν
  let : MeasurableSpace (ExtendedSpace HermiteSobolev.HDual rationalBusemannSlopes) := extendedSigma ν
  let : IsProbabilityMeasure (extendedProbability ν) :=
    ⟨(Measure.completion_apply ν Set.univ).trans measure_univ⟩
  -- Both extended conclusions hold on the same law and field.
  obtain ⟨E, hEm, hEone, hcone⟩ :=
    extended_point_cone_bounds ι P W hW hrecall Z hZ BM hBM _ hdense ν hces F hF
  obtain ⟨G, hGm, hGone, hpoint⟩ :=
    extended_point_ratio_limit ι P W hW hrecall Z hZ BM hBM _ hdense ν hces F hF
  have hEae : ∀ᵐ p ∂extendedProbability ν, p ∈ E := (mem_ae_iff_prob_eq_one hEm).2 hEone
  have hGae : ∀ᵐ p ∂extendedProbability ν, p ∈ G := (mem_ae_iff_prob_eq_one hGm).2 hGone
  have hjoint : ∀ᵐ p ∂extendedProbability ν, p ∈ E ∧ p ∈ G ∧ F p = B (extendedBase p) := by
    filter_upwards [hEae, hGae, heq] with p hp hq hr
    exact ⟨hp, hq, hr⟩
  -- Descend the single joint event to the completed original-noise law.
  have hdesc := exists_fiber_witness_ae ν P.1 hbase _ hjoint
  let : MeasurableSpace HermiteSobolev.HDual := HermiteSobolev.completedSigma P.1
  let : IsProbabilityMeasure P.1 := P.property.1
  let : IsProbabilityMeasure (HermiteSobolev.completedMeasure P.1) := ⟨measure_univ (μ := P.1)⟩
  obtain ⟨N, hNsub, hNm, hN⟩ := exists_measurable_superset_of_null (ae_iff.mp hdesc)
  refine ⟨Nᶜ, hNm.compl, (prob_compl_eq_one_iff hNm).mpr hN, ?_⟩
  intro ω hω
  have hw := Classical.byContradiction (fun hn => hω (hNsub hn))
  obtain ⟨c, hc, hg, he⟩ := hw
  have hc' := hcone (ω, c) hc
  have hg' := hpoint (ω, c) hg
  change F (ω, c) = B ω at he
  rw [he] at hc' hg'
  exact ⟨hc', hg'⟩

end KPZErgodicity
end
