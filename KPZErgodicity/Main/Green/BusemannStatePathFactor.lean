module

public import KPZErgodicity.Frozen.Main.StationaryTuple.BusemannTupleState
public import KPZErgodicity.Frozen.Main.StationaryTuple.TupleTimeShift
public import KPZErgodicity.Frozen.Main.BusemannCovariance.SignedCocycleShift
public import KPZErgodicity.Main.Green.BoundedStateCylinders
public import KPZErgodicity.Frozen.Main.SignedCocycle.SignedCocycleSigma
public import KPZErgodicity.Frozen.Main.StationaryTuple.BusemannTuplePathLaw
public import KPZErgodicity.Main.Provider.BusemannErgodicity.BusemannShiftErgodic

@[expose] public section

namespace KPZErgodicity

/-- `busemannTupleDomain` is closed under the time component of `signedCocycleShift`. -/
theorem busemannTupleDomain_shift {n : ℕ} (lam : Fin n → ℝ) (u : ℝ)
    {b : SignedCocycle} (hb : b ∈ busemannTupleDomain lam) :
    signedCocycleShift u 0 b ∈ busemannTupleDomain lam := by
  constructor
  · -- Equal signs remain equal after the same endpoint translation.
    intro i
    change signedCocycleShift u 0 b (lam i) .minus =
      signedCocycleShift u 0 b (lam i) .plus
    ext q
    exact congrArg (fun f : ContinuousCocycle => f
      ((q.1.1 + u, q.1.2 + 0), (q.2.1 + u, q.2.2 + 0))) (hb.1 i)
  · -- Each shifted profile is the original profile at time t + u.
    intro t i
    simpa only [signedCocycleShift, ContinuousMap.coe_mk, add_zero] using hb.2 (t + u) i

/-- `busemannTupleState` intertwines `signedCocycleShift` and `tupleTimeShift`. -/
theorem busemannTupleState_shift {n : ℕ} (lam : Fin n → ℝ) (u : ℝ)
    (b : busemannTupleDomain lam) :
    busemannTupleState lam ⟨signedCocycleShift u 0 b.1,
      busemannTupleDomain_shift lam u b.2⟩ = tupleTimeShift u (busemannTupleState lam b) := by
  -- The two endpoint pairs differ only by the time translation.
  funext t i
  apply Subtype.ext
  apply Subtype.ext
  funext x
  simp only [busemannTupleState, signedCocycleShift, tupleTimeShift, ContinuousMap.coe_mk, add_zero]

open MeasureTheory AppendixCExtension

local instance : MeasurableSpace SignedCocycle := signedCocycleSigma

/-- `busemannTupleState` is measurable in the `signedCocycleSigma` subtype. -/
theorem busemannTupleState_measurable {n : ℕ} (lam : Fin n → ℝ) :
    Measurable (busemannTupleState lam) := by
  -- Rational state coordinates generate the state Borel sigma algebra.
  apply Measurable.of_eval
  intro t
  apply Measurable.of_eval
  intro i
  apply measurableEmbedding_boundedStateCoordinates.measurable_comp_iff.mp
  apply Measurable.of_eval
  intro q
  apply Measurable.subtype_mk
  have hev : Measurable (fun b : busemannTupleDomain lam =>
      b.1 (lam i) .minus ((t, 0), (t, (q : ℝ)))) := by
    have hc : Measurable (fun b : SignedCocycle => b (lam i) .minus) :=
      Measurable.of_comap_le (le_iSup_of_le (lam i) (le_iSup_of_le _ le_rfl))
    exact ((ContinuousMap.measurable_eval _).comp hc).comp measurable_subtype_coe
  -- The bounded coordinate is a continuous transform of a cocycle evaluation.
  exact hev.exp.div (measurable_const.add hev.exp)

-- The sample comap returns the completed measure when its domain is full.
private theorem sample_comap_map (P : Measure HermiteSobolev.HDual)
    (B : HermiteSobolev.HDual → SignedCocycle) {n : ℕ} (lam : Fin n → ℝ)
    (hset : @MeasurableSet HermiteSobolev.HDual (HermiteSobolev.completedSigma P)
      {ω | B ω ∈ busemannTupleDomain lam})
    (hfull : ∀ᵐ ω ∂HermiteSobolev.completedMeasure P, B ω ∈ busemannTupleDomain lam) :
    Measure.map (Subtype.val : BusemannTupleSample P B lam →
      NullMeasurableSpace HermiteSobolev.HDual P) (busemannTupleSampleMeasure P B lam) =
      HermiteSobolev.completedMeasure P := by
  -- Mapping the subtype comap yields restriction, which is unchanged on a full set.
  change Measure.map (Subtype.val : BusemannTupleSample P B lam →
    NullMeasurableSpace HermiteSobolev.HDual P) (Measure.comap Subtype.val _) = _
  exact (map_comap_subtype_coe hset _).trans (Measure.restrict_eq_self_of_ae_mem hfull)

/-- `busemann_shift_ergodic_provider` and `ergodic_ae_factor` imply stationarity
and nonzero-shift ergodicity of `busemannTuplePathLaw` on a measurable full domain. -/
theorem busemannTuplePathLaw_stationary_ergodic
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (B : HermiteSobolev.HDual → SignedCocycle)
    (hB : is_original_noise_busemann P.1 W Z B)
    {n : ℕ} (lam : Fin n → ℝ)
    (hdom : MeasurableSet (busemannTupleDomain lam))
    (hfull : ∀ᵐ b ∂busemannLaw P.1 B, b ∈ busemannTupleDomain lam) :
    (∀ u : ℝ, MeasurePreserving (tupleTimeShift u) (busemannTuplePathLaw P.1 B lam)
      (busemannTuplePathLaw P.1 B lam)) ∧
    ∀ u : ℝ, u ≠ 0 → Ergodic (tupleTimeShift u) (busemannTuplePathLaw P.1 B lam) := by
  let : MeasurableSpace HermiteSobolev.HDual := HermiteSobolev.completedSigma P.1
  let : IsProbabilityMeasure P.1 := P.property.1
  let : IsProbabilityMeasure (HermiteSobolev.completedMeasure P.1) :=
    ⟨measure_univ (μ := P.1)⟩
  let : IsProbabilityMeasure (busemannLaw P.1 B) := by
    change IsProbabilityMeasure (Measure.map B (HermiteSobolev.completedMeasure P.1))
    exact (Measure.isProbabilityMeasure_map_iff hB.1.aemeasurable).2 inferInstance
  -- A full probability domain has a point, supplying a value for measurable extension.
  obtain ⟨b, hb⟩ := hfull.exists
  let b₀ : busemannTupleDomain lam := ⟨b, hb⟩
  obtain ⟨F, hF, hFval⟩ := (MeasurableEmbedding.subtype_coe hdom).exists_measurable_extend
    (busemannTupleState_measurable lam) (fun _ => ⟨busemannTupleState lam b₀⟩)
  have hFval' (c : busemannTupleDomain lam) : F c.1 = busemannTupleState lam c :=
    congrFun hFval c
  -- Pull the full domain back through the completed Busemann law.
  have hsample : ∀ᵐ ω ∂HermiteSobolev.completedMeasure P.1,
      B ω ∈ busemannTupleDomain lam := by
    exact (ae_map_iff hB.1.aemeasurable hdom).mp hfull
  have hsampleSet : MeasurableSet {ω : HermiteSobolev.HDual |
      B ω ∈ busemannTupleDomain lam} := hB.1 hdom
  have hsubmap := sample_comap_map P.1 B lam hsampleSet hsample
  -- Composing the full-domain inclusion with B identifies the literal sample law.
  have hlaw : Measure.map F (busemannLaw P.1 B) = busemannTuplePathLaw P.1 B lam := by
    change Measure.map F (Measure.map B (HermiteSobolev.completedMeasure P.1)) = _
    rw [Measure.map_map hF hB.1, ← hsubmap]
    calc
      _ = Measure.map (fun ω : BusemannTupleSample P.1 B lam => F (B ω.1))
          (busemannTupleSampleMeasure P.1 B lam) :=
        Measure.map_map (g := F ∘ B)
          (f := (Subtype.val : BusemannTupleSample P.1 B lam →
            (@NullMeasurableSpace HermiteSobolev.HDual HermiteSobolev.instMeasurableSpaceHDual P.1)))
          (hF.comp hB.1) measurable_subtype_coe
      _ = _ := by
        apply congrArg (fun f => Measure.map f (busemannTupleSampleMeasure P.1 B lam))
        funext ω
        exact hFval' ⟨B ω.1, ω.2⟩
  have hshiftmeas (u : ℝ) : Measurable (tupleTimeShift u :
      (ℝ → Fin n → State) → ℝ → Fin n → State) :=
    Measurable.of_eval fun t => measurable_pi_apply (t + u)
  -- Domain closure and the state identity give almost-everywhere equivariance.
  have hcomm (u : ℝ) : (fun b => F (signedCocycleShift u 0 b)) =ᵐ[busemannLaw P.1 B]
      (fun b => tupleTimeShift u (F b)) := by
    filter_upwards [hfull] with b hb
    rw [hFval' ⟨signedCocycleShift u 0 b, busemannTupleDomain_shift lam u hb⟩,
      hFval' ⟨b, hb⟩]
    exact busemannTupleState_shift lam u ⟨b, hb⟩
  -- Transfer the accepted cocycle ergodicity through the measurable factor.
  have herg (u : ℝ) (hu : u ≠ 0) : Ergodic (tupleTimeShift u)
      (busemannTuplePathLaw P.1 B lam) := by
    have hbase := busemann_shift_ergodic_provider ι P W hW hrecall Z hZ B hB u 0
      (by intro h; exact hu (congrArg Prod.fst h))
    have h := ErgodicTheory.ergodic_ae_factor (busemannLaw P.1 B)
      (signedCocycleShift u 0) (tupleTimeShift u) F hbase (hshiftmeas u) hF (hcomm u)
    rwa [hlaw] at h
  refine ⟨?_, herg⟩
  intro u
  -- At zero the shift is the identity; every other shift is already ergodic.
  by_cases hu : u = 0
  · subst u
    have heq : (tupleTimeShift 0 : (ℝ → Fin n → State) → ℝ → Fin n → State) = id := by
      funext p t
      simp only [tupleTimeShift, add_zero, id_eq]
    rw [heq]
    exact
      (MeasurePreserving.id (busemannTuplePathLaw P.1 B lam))
  · exact (herg u hu).toMeasurePreserving


end KPZErgodicity

end
