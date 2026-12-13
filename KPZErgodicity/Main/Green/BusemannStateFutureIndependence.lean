module

public import KPZErgodicity.Main.Green.BusemannStateMarginal
public import KPZErgodicity.Main.Busemann.OriginalBusemannPast
public import GreensCDRP.KM.GreenHeatReplacementAux2

@[expose] public section

namespace KPZErgodicity

open MeasureTheory ProbabilityTheory Filter

/-- The time-ordered Green domain restricted to source times after `s`. -/
abbrev FutureNormalizedGreenDomain (s : ℝ) :=
  {q : GreensCDRP.timeOrderedQuadruples // s ≤ q.1.1}

/-- The actual normalized Green field at β = 1 on the closed future domain. -/
def futureNormalizedGreen (Z : GreensCDRP.NormalizedGreenFunction) (s : ℝ) :
    C(FutureNormalizedGreenDomain s, ℝ) :=
  ⟨fun q => Z (q.1, 1), Z.continuous.comp (by fun_prop)⟩

/-- The complete future Green restriction is measurable in `originalFutureNoise`,
using `GreensCDRP.measurable_normalizedGreen_of_containment`. -/
theorem measurable_originalFutureNoise_green
    (P : Measure HermiteSobolev.HDual)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z) (s : ℝ) :
    Measurable[originalFutureNoise P W s] (fun ω => futureNormalizedGreen (Z ω) s) := by
  have hZc := GreensCDRP.isNormalizedGreenField_completion hZ
  let : MeasurableSpace HermiteSobolev.HDual := HermiteSobolev.completedSigma P
  let μ := HermiteSobolev.completedMeasure P
  have hnull : GreensCDRP.nullSigmaAlgebra μ ≤ originalFutureNoise P W s := by
    refine le_iInf fun a => le_iInf fun _ => ?_
    exact GreensCDRP.nullSigmaAlgebra_le_noiseSigma μ W _ _ _
  let : LocallyCompactSpace GreensCDRP.timeOrderedQuadruples :=
    (show IsClosed GreensCDRP.timeOrderedQuadruples from
      isClosed_le continuous_fst (continuous_fst.comp (continuous_snd.comp continuous_snd))).locallyCompactSpace
  let : LocallyCompactSpace (FutureNormalizedGreenDomain s) :=
    (show IsClosed {q : GreensCDRP.timeOrderedQuadruples | s ≤ q.1.1} from
      isClosed_le continuous_const (continuous_fst.comp continuous_subtype_val)).locallyCompactSpace
  -- Each slab lies in every earlier future band, including its null events.
  have hpt (q : FutureNormalizedGreenDomain s) :
      Measurable[originalFutureNoise P W s] (fun ω => futureNormalizedGreen (Z ω) s q) := by
    have hband (h : q.1.1.1 < q.1.1.2.2.1) :
        GreensCDRP.noiseSigma μ W q.1.1.1 q.1.1.2.2.1 (EReal.coe_lt_coe_iff.mpr h) ≤
          originalFutureNoise P W s := by
      refine le_iInf fun a => le_iInf fun ha => ?_
      exact GreensCDRP.noiseSigma_mono μ W _ _
        (EReal.coe_le_coe_iff.mpr (ha.le.trans q.2)) le_top
    exact GreensCDRP.measurable_normalizedGreen_of_containment μ W Z hZc
      q.1.1.1 q.1.1.2.1 q.1.1.2.2.1 q.1.1.2.2.2 q.1.2 hnull hband
  let : MeasurableSpace HermiteSobolev.HDual := originalFutureNoise P W s
  exact ContinuousMap.measurable_iff_eval.mpr hpt

/-- The anchored logarithmic profile is measurable in `busemannPastSigma`, by
`BusemannPastSigma` and `signedPastCocycle`. -/
theorem measurable_busemann_anchored_past_profile
    (B : HermiteSobolev.HDual → SignedCocycle) (s lam : ℝ) :
    Measurable[busemannPastSigma B s] (fun ω =>
      (⟨fun x => B ω lam .minus ((s, 0), (s, x)), by fun_prop⟩ : C(ℝ, ℝ))) := by
  let : MeasurableSpace HermiteSobolev.HDual := busemannPastSigma B s
  have hp : Measurable (fun ω => signedPastCocycle (B ω) lam .minus s) :=
    Measurable.of_comap_le (le_iSup_of_le lam (le_iSup_of_le .minus le_rfl))
  -- Evaluate the past restriction at the two endpoints on the time cut.
  apply ContinuousMap.measurable_iff_eval.mpr
  intro x
  exact (ContinuousMap.measurable_eval (((⟨s, le_rfl⟩, 0), (⟨s, le_rfl⟩, x)) :
    BusemannPastPoint s × BusemannPastPoint s)).comp hp

/-- The fixed-time normalized profile domain is past measurable, using
`measurableSet_brownian_profile_domain` and the past restriction. -/
theorem measurableSet_busemann_fixed_profile_domain
    (B : HermiteSobolev.HDual → SignedCocycle) (s lam : ℝ) :
    @MeasurableSet _ (busemannPastSigma B s) {ω |
      (fun x => Real.exp (B ω lam .minus ((s, 0), (s, x)))) ∈ GreensCDRP.cicm ∧
      Real.exp (B ω lam .minus ((s, 0), (s, 0))) = 1} := by
  let L : HermiteSobolev.HDual → C(ℝ, ℝ) := fun ω =>
    ⟨fun x => B ω lam .minus ((s, 0), (s, x)), by fun_prop⟩
  have hL : Measurable[busemannPastSigma B s] L :=
    measurable_busemann_anchored_past_profile B s lam
  -- The profile domain and normalization are measurable conditions on the log path.
  have heq : {ω | (fun x => Real.exp (B ω lam .minus ((s, 0), (s, x)))) ∈
      GreensCDRP.cicm ∧ Real.exp (B ω lam .minus ((s, 0), (s, 0))) = 1} =
      L ⁻¹' (brownianProfileDomain 0 ∩ {f | f 0 = 0}) := by
    ext ω
    simp [L, brownianProfileDomain, KPZInvariance.initialProfile]
  rw [heq]
  exact ((measurableSet_brownian_profile_domain 0).inter
    ((measurableSet_singleton 0).preimage (ContinuousMap.measurable_eval 0))).preimage hL

/-- A fixed-time state is a measurable factor of the past path on its full
profile domain, using `measurableSet_brownian_profile_domain` and
`AppendixCExtension.measurable_state_iff`. -/
theorem exists_measurable_busemann_past_state
    (B : HermiteSobolev.HDual → SignedCocycle) (s lam : ℝ)
    (z₀ : AppendixCExtension.State) :
    ∃ F : HermiteSobolev.HDual → AppendixCExtension.State,
      Measurable[busemannPastSigma B s] F ∧
      ∀ (ω : HermiteSobolev.HDual)
        (h : (fun x => Real.exp (B ω lam .minus ((s, 0), (s, x)))) ∈ GreensCDRP.cicm ∧
          Real.exp (B ω lam .minus ((s, 0), (s, 0))) = 1),
        F ω = ⟨⟨fun x => Real.exp (B ω lam .minus ((s, 0), (s, x))), h.1⟩, h.2⟩ := by
  let D : Set C(ℝ, ℝ) := {f | (fun x => Real.exp (f x)) ∈ GreensCDRP.cicm ∧
    Real.exp (f 0) = 1}
  have hD : MeasurableSet D := by
    have heq : D = brownianProfileDomain 0 ∩ {f | f 0 = 0} := by
      ext f
      simp [D, brownianProfileDomain, KPZInvariance.initialProfile]
    rw [heq]
    exact (measurableSet_brownian_profile_domain 0).inter
      ((measurableSet_singleton 0).preimage (ContinuousMap.measurable_eval 0))
  let S : D → AppendixCExtension.State := fun f =>
    ⟨⟨fun x => Real.exp (f.1 x), f.2.1⟩, f.2.2⟩
  have hS : Measurable S := by
    -- Rational evaluations generate the State sigma algebra.
    apply (AppendixCExtension.measurable_state_iff S).mpr
    intro q
    exact ((ContinuousMap.measurable_eval (q : ℝ)).comp measurable_subtype_coe).exp
  -- Extend on the ambient path space, then compose with the past readout.
  obtain ⟨G, hG, hGval⟩ := (MeasurableEmbedding.subtype_coe hD).exists_measurable_extend
    hS (fun _ => ⟨z₀⟩)
  let L : HermiteSobolev.HDual → C(ℝ, ℝ) := fun ω =>
    ⟨fun x => B ω lam .minus ((s, 0), (s, x)), by fun_prop⟩
  refine ⟨G ∘ L, hG.comp (measurable_busemann_anchored_past_profile B s lam), ?_⟩
  intro ω h
  exact congrFun hGval ⟨L ω, h⟩

/-- The fixed-time Busemann state and the actual future Green field have the
product law, by `original_busemann_past_noise` and
`stationary_busemann_state_marginal` (thm:unique.i). -/
theorem stationary_busemann_state_future_product_law
    (ι : HermiteSobolev.Inclusion) (U : HermiteSobolev.L2Actions)
    (R : HermiteSobolev.TestActions ι U) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (B : HermiteSobolev.HDual → SignedCocycle)
    (hB : is_original_noise_busemann P.1 W Z B)
    (Q : Measure C(ℝ, ℝ)) [IsProbabilityMeasure Q]
    (hQ : PathLaws.IsTwoSidedBrownianReal (fun b : C(ℝ, ℝ) => b) Q)
    (s lam : ℝ) :
    letI : MeasurableSpace HermiteSobolev.HDual := HermiteSobolev.completedSigma P.1
    ∃ F : HermiteSobolev.HDual → AppendixCExtension.State,
      Measurable[busemannPastSigma B s] F ∧
      (∀ᵐ ω ∂HermiteSobolev.completedMeasure P.1,
        ∃ h : (fun x => Real.exp (B ω lam .minus ((s, 0), (s, x)))) ∈ GreensCDRP.cicm ∧
          Real.exp (B ω lam .minus ((s, 0), (s, 0))) = 1,
          F ω = ⟨⟨fun x => Real.exp (B ω lam .minus ((s, 0), (s, x))), h.1⟩, h.2⟩) ∧
      Measure.map (fun ω => (F ω, futureNormalizedGreen (Z ω) s))
          (HermiteSobolev.completedMeasure P.1) =
        (brownianStateLaw Q lam).prod
          (Measure.map (fun ω => futureNormalizedGreen (Z ω) s)
            (HermiteSobolev.completedMeasure P.1)) := by
  have hWc := GreensCDRP.isWhiteNoise_completion hW
  have hbase := original_busemann_past_noise ι P W hW hrecall Z hZ B hB s
  have hfull := stationary_busemann_anchored_profile_ae ι U R P W hW hrecall Z hZ B hB Q hQ s lam
  let : IsProbabilityMeasure P.1 := P.2.1
  let : MeasurableSpace HermiteSobolev.HDual := HermiteSobolev.completedSigma P.1
  let μ := HermiteSobolev.completedMeasure P.1
  let : IsProbabilityMeasure μ := ⟨measure_univ (μ := P.1)⟩
  let D : Set HermiteSobolev.HDual := {ω |
    (fun x => Real.exp (B ω lam .minus ((s, 0), (s, x)))) ∈ GreensCDRP.cicm ∧
      Real.exp (B ω lam .minus ((s, 0), (s, 0))) = 1}
  obtain ⟨ω₀, hω₀⟩ := hfull.exists
  let z₀ : AppendixCExtension.State :=
    ⟨⟨fun x => Real.exp (B ω₀ lam .minus ((s, 0), (s, x))), hω₀.1⟩, hω₀.2⟩
  obtain ⟨F, hF, hFval⟩ := exists_measurable_busemann_past_state B s lam z₀
  -- Both time-cut sigma algebras are contained in the completed sigma algebra.
  have hpast : busemannPastSigma B s ≤ HermiteSobolev.completedSigma P.1 := by
    apply hbase.1.trans
    apply (iInf_le_of_le (s + 1) (iInf_le_of_le (show s < s + 1 by linarith) le_rfl)).trans
    exact GreensCDRP.noiseSigma_le μ W hWc.1 _ _ _
  have hfuture : originalFutureNoise P.1 W s ≤ HermiteSobolev.completedSigma P.1 := by
    apply (iInf_le_of_le (s - 1) (iInf_le_of_le (show s - 1 < s by linarith) le_rfl)).trans
    exact GreensCDRP.noiseSigma_le μ W hWc.1 _ _ _
  have hFm : Measurable F := hF.mono hpast le_rfl
  have hG := measurable_originalFutureNoise_green P.1 W Z hZ s
  have hGm : Measurable (fun ω => futureNormalizedGreen (Z ω) s) := hG.mono hfuture le_rfl
  have hD : MeasurableSet D := hpast _ (measurableSet_busemann_fixed_profile_domain B s lam)
  have hsub : Measure.map (Subtype.val : D → HermiteSobolev.HDual)
      (Measure.comap Subtype.val μ) = μ := by
    rw [map_comap_subtype_coe hD]
    exact Measure.restrict_eq_self_of_ae_mem hfull
  -- The extension agrees with the literal subtype state, hence has its Brownian law.
  have hlaw : Measure.map F μ = brownianStateLaw Q lam := by
    rw [← hsub, Measure.map_map hFm measurable_subtype_coe]
    have heq : F ∘ (Subtype.val : D → HermiteSobolev.HDual) =
        (fun ω : D => (⟨⟨fun x => Real.exp (B ω.1 lam .minus ((s, 0), (s, x))),
          ω.2.1⟩, ω.2.2⟩ : AppendixCExtension.State)) := by
      funext ω
      exact hFval ω.1 ω.2
    rw [heq]
    exact stationary_busemann_state_marginal ι U R P W hW hrecall Z hZ B hB Q hQ s lam
  -- Independent sigma algebras yield the product law for their readouts.
  have hind : IndepFun F (fun ω => futureNormalizedGreen (Z ω) s) μ :=
    indep_of_indep_of_le_right (indep_of_indep_of_le_left hbase.2 hF.comap_le) hG.comap_le
  refine ⟨F, hF, ?_, ?_⟩
  · filter_upwards [hfull] with ω hω
    exact ⟨hω, hFval ω hω⟩
  · rw [hind.map_prod_eq_prod_map_map hFm.aemeasurable hGm.aemeasurable, hlaw]

end KPZErgodicity
end
