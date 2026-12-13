module

public import KPZErgodicity.Main.Shape.CesaroAddedSlopeSignedIdentification
public import KPZErgodicity.Main.Shape.CesaroTwoSidedTemporalShape
public import KPZErgodicity.Main.Busemann.CesaroSignedMeasurability
public import KPZErgodicity.Main.Busemann.CesaroEnlargedSlopeLaw
public import KPZErgodicity.Frozen.Main.CocycleDrift.IsConditionalTimeDrift
public import KPZErgodicity.Frozen.Main.CocycleDrift.CocycleTimeSlope

@[expose] public section

namespace KPZErgodicity

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal BigOperators

private theorem projection_translation
    {ι : HermiteSobolev.Inclusion} {V : HermiteSobolev.L2Actions}
    (R : HermiteSobolev.TestActions ι V) (D : Set ℝ) (lam : ℝ)
    (p : ExtendedSpace HermiteSobolev.HDual (insert lam D)) :
    (extendedTranslation R (insert lam D) 1 0 p).1 =
      (extendedTranslation R D 1 0
        (p.1, fun l : D => p.2 ⟨l.1, subset_insert lam D l.2⟩)).1 ∧
    (fun l : D => (extendedTranslation R (insert lam D) 1 0 p).2
      ⟨l.1, subset_insert lam D l.2⟩) =
      (extendedTranslation R D 1 0
        (p.1, fun l : D => p.2 ⟨l.1, subset_insert lam D l.2⟩)).2 := by
  -- Restriction commutes with translation of each indexed coordinate.
  constructor <;> rfl

private theorem signed_temporal_edge_integrable
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (D : Set ℝ) [Countable D] (hdense : Dense D)
    (ν : Measure (ExtendedSpace HermiteSobolev.HDual D))
    (hconstructed : is_cesaro_limit_law P BM D Z ν)
    (F : ExtendedSpace HermiteSobolev.HDual D → SignedCocycle)
    (hF : is_dense_signed_extension ν F) :
    ∀ lam : ℝ, Integrable (cocycleTimeEdge F lam .minus) (extendedProbability ν) := by
  classical
  intro lam
  let : MeasurableSpace (ExtendedSpace HermiteSobolev.HDual D) := extendedSigma ν
  let : Countable ↥(insert lam D) := ((Set.to_countable D).insert lam).to_subtype
  -- Insert the fixed slope into the constructed law and retain its projection.
  obtain ⟨_, _, _, _, _, _, _, μ, _, _, _, _, _, _, _, hμ, hmap⟩ :=
    exists_cesaro_limit_law_enlarged_slope ι P W hW Z hZ BM hBM D
      (Set.to_countable D) hdense lam ν hconstructed
  let : MeasurableSpace (ExtendedSpace HermiteSobolev.HDual (insert lam D)) := extendedSigma μ
  let π : ExtendedSpace HermiteSobolev.HDual (insert lam D) →
      ExtendedSpace HermiteSobolev.HDual D :=
    fun p => (p.1, fun l : D => p.2 ⟨l.1, subset_insert lam D l.2⟩)
  let d : ↥(insert lam D) := ⟨lam, mem_insert lam D⟩
  have hp := completed_enlarged_slope_projection D lam ν μ hmap
  have hid := cesaro_added_slope_signed_identification ι P W hW Z hZ BM hBM D hdense
    lam ν μ hmap hconstructed hμ F hF
  have hFm := measurable_cesaro_signed_of_dense_limits D hdense ν F hF
  have hcoord : Measurable (fun p => F p lam .minus) := by
    have hev : @Measurable _ _ signedCocycleSigma (borel ContinuousCocycle)
        (fun b : SignedCocycle => b lam .minus) :=
      Measurable.of_comap_le (le_iSup_of_le lam (le_iSup_of_le .minus le_rfl))
    exact hev.comp hFm
  have hedge : Measurable (cocycleTimeEdge F lam .minus) :=
    (ContinuousMap.measurable_eval ((0, 0), (1, 0))).comp hcoord
  have hμcopy := hμ
  obtain ⟨_, _, _, _, _, hμprob, _, _⟩ := hμcopy
  let : IsProbabilityMeasure μ := hμprob
  let : IsProbabilityMeasure (extendedProbability μ) :=
    ⟨(Measure.completion_apply μ Set.univ).trans measure_univ⟩
  have hμedge := (cesaro_dense_temporal_edge_memLp_four ι P W hW Z hZ BM hBM
    (insert lam D) μ hμ d).integrable (by norm_num)
  have heq : (cocycleTimeEdge F lam .minus ∘ π) =ᵐ[extendedProbability μ]
      (fun p => extendedBusemann p d ((0, 0), (1, 0))) := by
    filter_upwards [hid] with p h
    exact congrArg (fun b : ContinuousCocycle => b ((0, 0), (1, 0))) (h .minus)
  -- Transfer the fourth-moment bound back along the completed projection.
  exact (hp.integrable_comp hedge.aestronglyMeasurable).mp (hμedge.congr heq.symm)

/-- The signed CDRP temporal edge has conditional drift `a_mu` (KE40). -/
theorem conditional_time_drift_provider
    (ι : HermiteSobolev.Inclusion) (V : HermiteSobolev.L2Actions)
    (R : HermiteSobolev.TestActions ι V) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (D : Set ℝ) [Countable D] (hdense : Dense D)
    (ν : Measure (ExtendedSpace HermiteSobolev.HDual D))
    (hconstructed : is_cesaro_limit_law P BM D Z ν)
    (F : ExtendedSpace HermiteSobolev.HDual D → SignedCocycle)
    (hF : is_dense_signed_extension ν F) :
    ∀ lam : ℝ, is_conditional_time_drift ν R F lam (fun _ => cocycleTimeSlope lam) := by
  classical
  intro lam
  let : MeasurableSpace (ExtendedSpace HermiteSobolev.HDual D) := extendedSigma ν
  let : Countable ↥(insert lam D) := ((Set.to_countable D).insert lam).to_subtype
  have hf := signed_temporal_edge_integrable ι P W hW Z hZ BM hBM D hdense ν hconstructed F hF lam
  refine ⟨hf, ?_⟩
  -- Enlarge at the fixed slope, keeping the original completed projection.
  obtain ⟨_, _, _, _, _, _, _, μ, _, _, _, _, _, _, _, hμ, hmap⟩ :=
    exists_cesaro_limit_law_enlarged_slope ι P W hW Z hZ BM hBM D
      (Set.to_countable D) hdense lam ν hconstructed
  let : MeasurableSpace (ExtendedSpace HermiteSobolev.HDual (insert lam D)) := extendedSigma μ
  let π : ExtendedSpace HermiteSobolev.HDual (insert lam D) →
      ExtendedSpace HermiteSobolev.HDual D :=
    fun p => (p.1, fun l : D => p.2 ⟨l.1, subset_insert lam D l.2⟩)
  let d : ↥(insert lam D) := ⟨lam, mem_insert lam D⟩
  have hp := completed_enlarged_slope_projection D lam ν μ hmap
  have hid := cesaro_added_slope_signed_identification ι P W hW Z hZ BM hBM D hdense
    lam ν μ hmap hconstructed hμ F hF
  have hμcopy := hμ
  obtain ⟨U', hr', hk', hU', S', hprob', hS', hw'⟩ := hμcopy
  let : IsProbabilityMeasure μ := hprob'
  let : IsProbabilityMeasure (extendedProbability μ) :=
    ⟨(Measure.completion_apply μ Set.univ).trans measure_univ⟩
  have hT' := extended_cesaro_limit_translation_measurePreserving ι V R P W hW hrecall
    Z hZ BM hBM (insert lam D) U' hU' hr' hk' μ S' hS' hw' 1 0
  have hc : ∀ n : ℕ, ∀ p, π ((extendedTranslation R (insert lam D) 1 0)^[n] p) =
      (extendedTranslation R D 1 0)^[n] (π p) := by
    intro n p
    induction n generalizing p with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih p]
      exact Prod.ext (projection_translation R D lam _).1 (projection_translation R D lam _).2
  have hall : ∀ᵐ p ∂extendedProbability μ, ∀ n : ℕ,
      F (π ((extendedTranslation R (insert lam D) 1 0)^[n] p)) lam .minus =
        extendedBusemann ((extendedTranslation R (insert lam D) 1 0)^[n] p) d := by
    apply ae_all_iff.mpr
    intro n
    exact ((hT'.iterate n).quasiMeasurePreserving.ae hid).mono (fun p h => h .minus)
  obtain ⟨U, hr, hk, hU, S, hprob, hS, hw⟩ := hconstructed
  let : IsProbabilityMeasure ν := hprob
  let : IsProbabilityMeasure (extendedProbability ν) :=
    ⟨(Measure.completion_apply ν Set.univ).trans measure_univ⟩
  -- The original orbit averages converge to its own invariant conditional expectation.
  have hT := extended_cesaro_limit_translation_measurePreserving ι V R P W hW hrecall
    Z hZ BM hBM D U hU hr hk ν S hS hw 1 0
  have horig := ErgodicTheory.tendsto_cesaro_of_measurePreserving _ _ hT _ hf
  have hedge := cesaro_temporal_edge_condExp_limit ι V R P W hW hrecall Z hZ BM hBM
    (insert lam D) μ hμ d
  have hinc := cesaro_temporal_increment_condExp_limit ι V R P W hW hrecall Z hZ BM hBM
    (insert lam D) μ hμ d
  have hslope := cesaro_positive_temporal_slope_ae ι V R P W hW hrecall Z hZ BM hBM
    (insert lam D) μ hμ
  let g := (extendedProbability ν)[cocycleTimeEdge F lam .minus | cocycleTimeInvariant ν R]
  have hpull : ∀ᵐ p ∂extendedProbability μ, cocycleTimeSlope lam = g (π p) := by
    filter_upwards [hp.quasiMeasurePreserving.ae horig, hall, hedge, hinc, hslope] with p ho ha he hi hs
    have hl : Tendsto (fun n : ℕ => (((n + 1 : ℕ) : ℝ)⁻¹ *
        ∑ j ∈ Finset.range (n + 1), extendedBusemann
          ((extendedTranslation R (insert lam D) 1 0)^[j] p) d ((0, 0), (1, 0))))
        atTop (𝓝 (g (π p))) := by
      convert ho using 1
      funext n
      congr 1
      apply Finset.sum_congr rfl
      intro j hj
      rw [← hc j p]
      exact congrArg (fun b : ContinuousCocycle => b ((0, 0), (1, 0))) (ha j).symm
    have heq := tendsto_nhds_unique hl he
    have hval := tendsto_nhds_unique hi (hs d)
    dsimp [cocycleTimeSlope] at *
    linarith
  -- Descend the measurable equality event through the measure-preserving projection.
  have hg : Measurable g := (stronglyMeasurable_condExp.mono
    (MeasurableSpace.invariants_le (extendedTranslation R D 1 0))).measurable
  have hset : MeasurableSet {p | cocycleTimeSlope lam = g p} :=
    measurableSet_eq_fun measurable_const hg
  have hdesc := (ae_map_iff hp.measurable.aemeasurable hset).2 hpull
  rw [hp.map_eq] at hdesc
  exact hdesc

end KPZErgodicity

end
