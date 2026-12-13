module

public import KPZErgodicity.Main.Green.BusemannTupleDomainEvent
public import KPZErgodicity.Main.Green.BusemannStatePathFactor
public import KPZErgodicity.Frozen.Main.StationaryTuple.BusemannTupleProfilePathLaw

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter AppendixCExtension
open scoped Topology

local instance : MeasurableSpace SignedCocycle := signedCocycleSigma

-- The measurable full sample domain supports the literal comap probability.
private theorem sample_probability (P : Measure HermiteSobolev.HDual)
    [IsProbabilityMeasure P] (B : HermiteSobolev.HDual → SignedCocycle)
    {n : ℕ} (lam : Fin n → ℝ)
    (hset : @MeasurableSet _ (HermiteSobolev.completedSigma P)
      {ω | B ω ∈ busemannTupleDomain lam})
    (hfull : ∀ᵐ ω ∂HermiteSobolev.completedMeasure P, B ω ∈ busemannTupleDomain lam) :
    IsProbabilityMeasure (busemannTupleSampleMeasure P B lam) := by
  let : MeasurableSpace HermiteSobolev.HDual := HermiteSobolev.completedSigma P
  let : IsProbabilityMeasure (HermiteSobolev.completedMeasure P) :=
    ⟨measure_univ (μ := P)⟩
  exact (MeasurableEmbedding.subtype_coe hset).isProbabilityMeasure_comap (by
    filter_upwards [hfull] with ω hω
    exact ⟨⟨ω, hω⟩, rfl⟩)

-- Extend the guarded state readout on the completed sample space and identify its law.
private theorem sample_state_extension (P : Measure HermiteSobolev.HDual)
    [IsProbabilityMeasure P] (B : HermiteSobolev.HDual → SignedCocycle)
    (hB : @Measurable _ _ (HermiteSobolev.completedSigma P) signedCocycleSigma B)
    {n : ℕ} (lam : Fin n → ℝ)
    (hset : @MeasurableSet _ (HermiteSobolev.completedSigma P)
      {ω | B ω ∈ busemannTupleDomain lam})
    (hfull : ∀ᵐ ω ∂HermiteSobolev.completedMeasure P, B ω ∈ busemannTupleDomain lam) :
    ∃ F : NullMeasurableSpace HermiteSobolev.HDual P → ℝ → Fin n → State,
      @Measurable _ _ (HermiteSobolev.completedSigma P) _ F ∧
      (∀ ω (hω : B ω ∈ busemannTupleDomain lam),
        F ω = busemannTupleState lam ⟨B ω, hω⟩) ∧
      Measure.map F (HermiteSobolev.completedMeasure P) = busemannTuplePathLaw P B lam := by
  let : MeasurableSpace HermiteSobolev.HDual := HermiteSobolev.completedSigma P
  let : IsProbabilityMeasure (HermiteSobolev.completedMeasure P) := ⟨measure_univ (μ := P)⟩
  let : IsProbabilityMeasure (busemannTupleSampleMeasure P B lam) :=
    sample_probability P B lam hset hfull
  -- Compose the measurable cocycle map with the guarded state readout.
  have hread : Measurable (fun ω : BusemannTupleSample P B lam =>
      busemannTupleState lam ⟨B ω.1, ω.2⟩) := by
    apply (busemannTupleState_measurable lam).comp
    exact (hB.comp measurable_subtype_coe).subtype_mk
  -- A point in the full domain supplies the measurable extension.
  obtain ⟨ω, hω⟩ := hfull.exists
  obtain ⟨F, hF, hFval⟩ := (MeasurableEmbedding.subtype_coe hset).exists_measurable_extend
    hread (fun _ => ⟨busemannTupleState lam ⟨B ω, hω⟩⟩)
  refine ⟨F, hF, fun ω hω => congrFun hFval ⟨ω, hω⟩, ?_⟩
  -- The subtype comap maps back to the completed law on the full event.
  have hmap : Measure.map (Subtype.val : BusemannTupleSample P B lam →
      (@NullMeasurableSpace HermiteSobolev.HDual HermiteSobolev.instMeasurableSpaceHDual P)) (busemannTupleSampleMeasure P B lam) =
      HermiteSobolev.completedMeasure P := by
    change Measure.map (Subtype.val : BusemannTupleSample P B lam →
      (@NullMeasurableSpace HermiteSobolev.HDual HermiteSobolev.instMeasurableSpaceHDual P)) (Measure.comap Subtype.val _) = _
    exact (map_comap_subtype_coe hset _).trans (Measure.restrict_eq_self_of_ae_mem hfull)
  -- Compose the subtype inclusion with the extension to recover the literal path law.
  calc
    Measure.map F (HermiteSobolev.completedMeasure P) =
        Measure.map F (Measure.map (Subtype.val : BusemannTupleSample P B lam →
          (@NullMeasurableSpace HermiteSobolev.HDual HermiteSobolev.instMeasurableSpaceHDual P))
          (busemannTupleSampleMeasure P B lam)) := congrArg (Measure.map F) hmap.symm
    _ = Measure.map (F ∘ (Subtype.val : BusemannTupleSample P B lam →
        (@NullMeasurableSpace HermiteSobolev.HDual HermiteSobolev.instMeasurableSpaceHDual P)))
        (busemannTupleSampleMeasure P B lam) :=
      Measure.map_map (g := F) (f := (Subtype.val : BusemannTupleSample P B lam →
        (@NullMeasurableSpace HermiteSobolev.HDual HermiteSobolev.instMeasurableSpaceHDual P)))
        hF measurable_subtype_coe
    _ = busemannTuplePathLaw P B lam := by
      exact congrArg (fun f : BusemannTupleSample P B lam → ℝ → Fin n → State =>
        Measure.map f (busemannTupleSampleMeasure P B lam)) hFval

private theorem zero_one_of_strong_mixing {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (T : Ω → Ω) (hmix : HermiteSobolev.IsStronglyMixing μ T)
    (A : Set Ω) (hA : MeasurableSet A) (hinv : T ⁻¹' A =ᵐ[μ] A) :
    μ A = 0 ∨ μ A = 1 := by
  let : IsProbabilityMeasure μ := hmix.1
  -- Measure preservation iterates almost-everywhere invariance.
  have hi (n : ℕ) : (T^[n]) ⁻¹' A =ᵐ[μ] A :=
    hmix.2.1.quasiMeasurePreserving.preimage_iterate_ae_eq n hinv
  have hmass (n : ℕ) : μ (A ∩ (T^[n]) ⁻¹' A) = μ A := by
    have he : A ∩ (T^[n]) ⁻¹' A =ᵐ[μ] A := by
      filter_upwards [hi n] with x hx
      simp only [Set.mem_inter_iff, Set.mem_preimage] at *
      rw [hx, and_self]
    exact measure_congr he
  -- Mixing the invariant event with itself identifies its mass with its square.
  have ht := hmix.2.2 A A hA hA
  have hc : Tendsto (fun n : ℕ => μ (A ∩ (T^[n]) ⁻¹' A)) atTop (𝓝 (μ A)) := by
    simp only [hmass, tendsto_const_nhds]
  have hp : μ A * μ A = μ A := tendsto_nhds_unique ht hc
  have hpR := congrArg ENNReal.toReal hp
  rw [ENNReal.toReal_mul] at hpR
  have hf : (μ A).toReal * ((μ A).toReal - 1) = 0 := by nlinarith
  have hd : (μ A).toReal = 0 ∨ (μ A).toReal = 1 := by
    rcases mul_eq_zero.mp hf with h | h
    · exact Or.inl h
    · exact Or.inr (sub_eq_zero.mp h)
  rcases hd with h | h
  · left
    rw [ENNReal.toReal_eq_zero_iff] at h
    exact h.resolve_right (measure_ne_top μ A)
  · right
    rw [ENNReal.toReal_eq_one_iff] at h
    exact h

-- Strong mixing gives ergodicity by the invariant-event zero-one argument.
private theorem ergodic_of_strong_mixing {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (T : Ω → Ω) (hmix : HermiteSobolev.IsStronglyMixing μ T) :
    Ergodic T μ := by
  let : IsProbabilityMeasure μ := hmix.1
  refine { hmix.2.1 with aeconst_set := ?_ }
  intro A hA hinv
  -- The exact invariance required by ergodicity implies almost-everywhere invariance.
  rcases zero_one_of_strong_mixing μ T hmix A hA (Filter.Eventually.of_forall
      (fun x => congrArg (fun S : Set Ω => x ∈ S) hinv)) with h | h
  · apply eventuallyEmptyOrUniv_iff'.2
    left
    simpa using h
  · apply eventuallyEmptyOrUniv_iff'.2
    right
    simpa using ((prob_compl_eq_zero_iff hA).2 h)


/-- The Busemann tuple and its profile path are stationary and totally ergodic
(`thm:inv-n.i`). -/
theorem busemann_tuple_stationary_totally_ergodic_provider
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (B : HermiteSobolev.HDual → SignedCocycle)
    (hB : is_original_noise_busemann P.1 W Z B) (n : ℕ) (lam : Fin n → ℝ) :
    @MeasurableSet _ (HermiteSobolev.completedSigma P.1)
      {ω | B ω ∈ busemannTupleDomain lam} ∧
    (∀ᵐ ω ∂HermiteSobolev.completedMeasure P.1, B ω ∈ busemannTupleDomain lam) ∧
    IsProbabilityMeasure (busemannTupleSampleMeasure P.1 B lam) ∧
    IsProbabilityMeasure (busemannTuplePathLaw P.1 B lam) ∧
    IsProbabilityMeasure (busemannTupleProfilePathLaw P.1 B lam) ∧
    (∀ r : ℝ, MeasurePreserving (tupleTimeShift r) (busemannTuplePathLaw P.1 B lam)
      (busemannTuplePathLaw P.1 B lam)) ∧
    (∀ r : ℝ, r ≠ 0 → Ergodic (tupleTimeShift r) (busemannTuplePathLaw P.1 B lam)) ∧
    (∀ r : ℝ, MeasurePreserving (tupleTimeShift r)
      (busemannTupleProfilePathLaw P.1 B lam) (busemannTupleProfilePathLaw P.1 B lam)) ∧
    ∀ r : ℝ, r ≠ 0 →
      Ergodic (tupleTimeShift r) (busemannTupleProfilePathLaw P.1 B lam) := by
  classical
  let : IsProbabilityMeasure P.1 := P.property.1
  let : MeasurableSpace HermiteSobolev.HDual := HermiteSobolev.completedSigma P.1
  let μ := HermiteSobolev.completedMeasure P.1
  let : IsProbabilityMeasure μ := ⟨measure_univ (μ := P.1)⟩
  -- Use the checked full sample event and extend its normalized state readout.
  obtain ⟨hset, hfull⟩ := original_busemann_tuple_domain_event ι P W hW hrecall Z hZ B hB lam
  let : IsProbabilityMeasure (busemannTupleSampleMeasure P.1 B lam) :=
    sample_probability P.1 B lam hset hfull
  obtain ⟨F, hF, hFval, hlaw⟩ := sample_state_extension P.1 B hB.1 lam hset hfull
  -- The state path law and its measurable profile image are probability laws.
  let : IsProbabilityMeasure (busemannTuplePathLaw P.1 B lam) := by
    rw [← hlaw]
    exact (Measure.isProbabilityMeasure_map_iff hF.aemeasurable).2 inferInstance
  let Q : (ℝ → Fin n → State) → ℝ → Fin n → Profile := fun p t i => (p t i).1
  have hQ : Measurable Q := by
    apply Measurable.of_eval
    intro t
    apply Measurable.of_eval
    intro i
    exact continuous_subtype_val.measurable.comp ((measurable_pi_apply i).comp (measurable_pi_apply t))
  let : IsProbabilityMeasure (busemannTupleProfilePathLaw P.1 B lam) := by
    change IsProbabilityMeasure (Measure.map Q (busemannTuplePathLaw P.1 B lam))
    exact (Measure.isProbabilityMeasure_map_iff hQ.aemeasurable).2 inferInstance
  have hshiftmeas {X : Type} [MeasurableSpace X] (u : ℝ) :
      Measurable (tupleTimeShift u : (ℝ → X) → ℝ → X) :=
    Measurable.of_eval fun t => measurable_pi_apply (t + u)
  -- Choose the canonical symmetry actions once for all time shifts.
  obtain ⟨U₀, hU, _⟩ := HermiteSobolev.L2Actions.exists_unique
  let U : HermiteSobolev.L2Actions := ⟨U₀, hU⟩
  obtain ⟨R₀, hR, _⟩ := HermiteSobolev.TestActions.exists_unique ι U
  let R : HermiteSobolev.TestActions ι U := ⟨R₀, hR⟩
  obtain ⟨G, hG, _⟩ := HermiteSobolev.TestActions.exists_unique_dualAutomorphisms ι U R
  have herg (u : ℝ) (hu : u ≠ 0) :
      Ergodic (tupleTimeShift u) (busemannTuplePathLaw P.1 B lam) := by
    have hn : (u, (0 : ℝ)) ≠ (0, 0) := by
      intro h
      exact hu (congrArg Prod.fst h)
    have hmix := (HermiteSobolev.canonical_generator_mixing ι U R P G hG).1 u 0 hn
    have hbase := ergodic_of_strong_mixing μ (G (.shift u 0)) hmix
    -- Covariance at -u reads the original sample as the -u shift of the shifted sample.
    obtain ⟨E, hE, hEone, hcov⟩ :=
      busemann_shift_covariance_provider ι U R P W hW hrecall Z hZ B hB (-u) 0
    have hae : ∀ᵐ ω ∂μ, ω ∈ E := by
      apply (ae_mem_iff_measure_eq hE.nullMeasurableSet).2
      simpa using hEone
    have hshiftfull : ∀ᵐ ω ∂μ, B (G (.shift u 0) ω) ∈ busemannTupleDomain lam :=
      hbase.toMeasurePreserving.quasiMeasurePreserving.ae hfull
    have hcomm : (fun ω => F (G (.shift u 0) ω)) =ᵐ[μ]
        (fun ω => tupleTimeShift u (F ω)) := by
      filter_upwards [hae, hfull, hshiftfull] with ω hω hd hdshift
      have hc : signedCocycleShift (-u) 0 (B (G (.shift u 0) ω)) = B ω := by
        funext a sig
        ext ⟨⟨s, x⟩, ⟨t, y⟩⟩
        have hh := hcov s x t y a sig ω hω
        simp only [neg_neg, neg_zero] at hh
        rw [← hG (.shift u 0)] at hh
        exact hh
      have hs := busemannTupleState_shift lam (-u) ⟨B (G (.shift u 0) ω), hdshift⟩
      have heq : F ω = tupleTimeShift (-u) (F (G (.shift u 0) ω)) := by
        rw [hFval ω hd, hFval _ hdshift]
        simpa only [hc] using hs
      funext t i
      have ht := congrFun (congrFun heq (t + u)) i
      simpa only [tupleTimeShift, add_assoc, add_neg_cancel, add_zero] using ht.symm
    -- The measurable equivariant factor has the literal tuple path law.
    have h := ErgodicTheory.ergodic_ae_factor μ (G (.shift u 0))
      (tupleTimeShift u) F hbase (hshiftmeas u) hF hcomm
    exact hlaw ▸ h
  -- The zero shift is the identity; all other state shifts are ergodic.
  have hpres (u : ℝ) : MeasurePreserving (tupleTimeShift u)
      (busemannTuplePathLaw P.1 B lam) (busemannTuplePathLaw P.1 B lam) := by
    by_cases hu : u = 0
    · subst u
      have hid : (tupleTimeShift 0 : (ℝ → Fin n → State) → ℝ → Fin n → State) = id := by
        funext p t
        simp only [tupleTimeShift, add_zero, id_eq]
      rw [hid]
      exact MeasurePreserving.id _
    · exact (herg u hu).toMeasurePreserving
  -- The profile projection commutes with time shifts and carries the exact path law.
  have hprofilecomm (u : ℝ) : (fun p => Q (tupleTimeShift u p)) =ᵐ[busemannTuplePathLaw P.1 B lam]
      (fun p => tupleTimeShift u (Q p)) := Filter.Eventually.of_forall fun _ => rfl
  have hprofileerg (u : ℝ) (hu : u ≠ 0) : Ergodic (tupleTimeShift u)
      (busemannTupleProfilePathLaw P.1 B lam) := by
    exact ErgodicTheory.ergodic_ae_factor _ _ _ Q (herg u hu) (hshiftmeas u) hQ (hprofilecomm u)
  have hprofilepres (u : ℝ) : MeasurePreserving (tupleTimeShift u)
      (busemannTupleProfilePathLaw P.1 B lam) (busemannTupleProfilePathLaw P.1 B lam) := by
    exact ErgodicTheory.measurePreserving_ae_factor _ _ _ Q (hpres u) (hshiftmeas u) hQ (hprofilecomm u)
  exact ⟨hset, hfull, inferInstance, inferInstance, inferInstance, hpres, herg, hprofilepres, hprofileerg⟩

end KPZErgodicity
end
