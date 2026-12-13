module

public import KPZHorizon.OCY.ScalingLimit
public import KPZHorizon.SHE.InvarianceInverseRescaling
public import KPZHorizon.SHE.RescaledBoundary
public import KPZHorizon.SHE.HorizonExponentialData
public import KPZHorizon.SHE.NormalizedBoundaryReadout
public import GreensCDRP.CanonicalNoise.GreenFieldPullback

/-! The independent coupling and common continuous realizations in H `872`–`873`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology PathLaws.Queues
open PathLaws.Polymer.SemiDiscrete

namespace KPZHorizon

/-- H `872`–`873`: choose the common Brownian rows and Green field on the
original white-noise space at the frozen temperature sequence. -/
theorem exists_she_invar_base_coupling {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (W : GreensCDRP.SpaceTimeNoise Ω)
    (hW : GreensCDRP.IsWhiteNoise P W) (β : PositiveTemperature) :
    ∃ B : ℕ+ → ℤ → Ω → C(ℝ, ℝ),
      (∀ N r, Measurable (B N r)) ∧
      (∀ N r, PathLaws.IsTwoSidedBrownianReal (B N r) P) ∧
      (∀ N, iIndepFun (B N) P) ∧
    ∃ Z : GreensCDRP.NormalizedGreenField Ω,
      GreensCDRP.IsNormalizedGreenField P W Z ∧
      Measurable (fun q : ↥GreensCDRP.strictTimeOrderedQuadruples × Ω =>
        GreensCDRP.sheGreen (Z q.2) β.1 q.1) ∧
      (∀ N : ℕ+, Measurable
        (fun q : ↥GreensCDRP.strictTimeOrderedQuadruples × Ω =>
          scaledOcyKernel (fun r => B N r q.2) (sheInvarTemperature β N) N q.1)) ∧
      (∀ p : ↥GreensCDRP.strictTimeOrderedQuadruples,
        (∀ N : ℕ+, Integrable (fun ω =>
          |scaledOcyKernel (fun r => B N r ω) (sheInvarTemperature β N) N p -
            GreensCDRP.sheGreen (Z ω) β.1 p| ^ 2) P) ∧
        Tendsto (fun N : ℕ+ => ∫ ω,
          |scaledOcyKernel (fun r => B N r ω) (sheInvarTemperature β N) N p -
            GreensCDRP.sheGreen (Z ω) β.1 p| ^ 2 ∂P) atTop (𝓝 0)) := by
  obtain ⟨_, _, B, hmB, hB, hiB, _, _, Z, hZ, hZm, hBm,
    _, _, _, _, _, _, hseries⟩ :=
    exists_ocy_scaling_coupling_impl P W hW β.1 β.2 (sheInvarTemperature β)
      (tendsto_sheInvarTemperature_scaling β)
  exact ⟨B, hmB, hB, hiB, Z, hZ, hZm, hBm,
    fun p => ⟨(hseries p).2.2.2.1, (hseries p).2.2.2.2.1⟩⟩

/-- H `873`, KH-E54: measure-preserving projection retains row independence. -/
theorem she_invar_indep_comp {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} {Q : Measure Ξ} {π : Ξ → Ω}
    (hπ : MeasurePreserving π Q P) (B : ℤ → Ω → C(ℝ, ℝ))
    (hm : ∀ r, Measurable (B r)) (hi : iIndepFun B P) :
    iIndepFun (fun r => B r ∘ π) Q := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro F sets hs
  have hset : MeasurableSet (⋂ r ∈ F, B r ⁻¹' sets r) :=
    MeasurableSet.biInter (Finset.countable_toSet F) fun r hr => hm r (hs r hr)
  have he : (⋂ r ∈ F, (B r ∘ π) ⁻¹' sets r) =
      π ⁻¹' (⋂ r ∈ F, B r ⁻¹' sets r) := by
    ext ω
    simp only [Set.mem_iInter, Set.mem_preimage, Function.comp_apply]
  rw [he, hπ.measure_preimage hset.nullMeasurableSet,
    hi.measure_inter_preimage_eq_mul F hs]
  apply Finset.prod_congr rfl
  intro r hr
  exact (hπ.measure_preimage ((hm r (hs r hr)).nullMeasurableSet)).symm

/-- H `873`: inclusions between full subtypes preserve their specified measures. -/
theorem she_invar_full_inclusion {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {S T : Set Ω} (mT : MeasurableSet T) (hST : S ⊆ T)
    (PS : Measure S) (PT : Measure T)
    (hS : PS.map Subtype.val = P) (hT : PT.map Subtype.val = P) :
    MeasurePreserving (fun ω : S => (⟨ω.1, hST ω.2⟩ : T)) PS PT := by
  refine ⟨measurable_subtype_coe.subtype_mk, ?_⟩
  apply (MeasurableEmbedding.subtype_coe mT).map_injective
  rw [Measure.map_map measurable_subtype_coe measurable_subtype_coe.subtype_mk]
  exact hS.trans hT.symm

/-- H `872`–`873`, KH-E53–54: fixed Brownian rows and Green field admit
all late normalized OCY paths and the SHE path on one measurable full subtype. -/
theorem exists_she_invar_continuous_realizations {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (W : GreensCDRP.SpaceTimeNoise Ω)
    (hW : GreensCDRP.IsWhiteNoise P W) (β : PositiveTemperature)
    (μ : Measure HorizonPath) (hμ : is_kpz_horizon_law β μ)
    (B : ℕ+ → ℤ → Ω → C(ℝ, ℝ)) (hmB : ∀ N r, Measurable (B N r))
    (hB : ∀ N r, PathLaws.IsTwoSidedBrownianReal (B N r) P)
    (hiB : ∀ N, iIndepFun (B N) P)
    (Z : GreensCDRP.NormalizedGreenField Ω) (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (t : ℝ) (ht : 0 < t) (k : ℕ) (lam : OrderedDrifts k) :
    ∃ N₀ : ℕ+, ∃ S : Set (Ω × HorizonPath),
      MeasurableSet S ∧ (P.prod μ) S = 1 ∧
    ∃ PS : ProbabilityMeasure S,
      Measure.map Subtype.val (PS : Measure S) = P.prod μ ∧
    ∃ U : ℕ+ → S → C(ℝ, Fin k → ℝ), ∃ V : S → C(ℝ, Fin k → ℝ),
      (∀ N, Measurable (U N)) ∧ Measurable V ∧
      (∀ (ω : S) (N : ℕ+), N₀ ≤ N →
        is_normalized_scaled_ocy_boundary (fun r => B N r ω.1.1)
          (sheInvarTemperature β N) N t ht (horizonExpProjection β lam.1 ω.1.2) (U N ω)) ∧
      (∀ ω : S, is_normalized_she_boundary (Z ω.1.1) β t ht
        (horizonExpProjection β lam.1 ω.1.2) (V ω)) ∧
      (∀ N, N₀ ≤ N → IdentDistrib (U N) (horizonExpProjection β lam.1) PS μ) := by
  classical
  let : IsProbabilityMeasure μ := hμ.1
  let R := P.prod μ
  have hfst : MeasurePreserving Prod.fst R P := measurePreserving_fst
  have hsnd : MeasurePreserving Prod.snd R μ := measurePreserving_snd
  let W' : GreensCDRP.SpaceTimeNoise (Ω × HorizonPath) := fun f ω => W f ω.1
  let B' (N : ℕ+) (r : ℤ) (ω : Ω × HorizonPath) := B N r ω.1
  let Z' : GreensCDRP.NormalizedGreenField (Ω × HorizonPath) := fun ω => Z ω.1
  have hW' := GreensCDRP.isWhiteNoise_comp_measurePreserving hfst hW
  have hZ' := GreensCDRP.isNormalizedGreenField_prod_fst μ hZ
  have hmB' (N : ℕ+) (r : ℤ) : Measurable (B' N r) := (hmB N r).comp measurable_fst
  have hB' (N : ℕ+) (r : ℤ) : PathLaws.IsTwoSidedBrownianReal (B' N r) R :=
    (hB N r).comp_measurePreserving hfst
  have hiB' (N : ℕ+) : iIndepFun (B' N) R :=
    she_invar_indep_comp hfst (B N) (hmB N) (hiB N)
  -- The uniform threshold concerns only the level and the finite drift tuple.
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (eventually_sheInvar_level_and_drifts β t ht lam)
  have hpre (N : ℕ+) : ∃ A : Set (Ω × HorizonPath), MeasurableSet A ∧ R A = 1 ∧
      ∃ Q : Measure A, IsProbabilityMeasure Q ∧ Q.map Subtype.val = R ∧
      ∃ U : A → C(ℝ, Fin k → ℝ), Measurable U ∧
        (N₀ ≤ N → ∀ ω : A, is_normalized_scaled_ocy_boundary (fun r => B' N r ω.1)
          (sheInvarTemperature β N) N t ht (horizonExpProjection β lam.1 ω.1.2) (U ω)) ∧
        (N₀ ≤ N → IdentDistrib U (horizonExpProjection β lam.1) Q μ) := by
    by_cases hN : N₀ ≤ N
    · let T := sheInvarInverseRescaling β N
      have mT := measurable_sheInvarInverseRescaling β N
      have hT := sheInvarInverseRescaling_map β N μ hμ
      have hHN : R.map (T ∘ Prod.snd) = μ.map T := by
        rw [← Measure.map_map mT measurable_snd, hsnd.map_eq]
      have hi : IndepFun (fun ω : Ω × HorizonPath => fun r => B' N r ω)
          (T ∘ Prod.snd) R :=
        (indepFun_prod (Measurable.of_eval (hmB N)) mT)
      obtain ⟨_, A, mA, hA, Q, hQ, hQmap, U, mU, _, hU, hlaw⟩ :=
        she_invar_rescaled_boundary_law_impl R β μ hμ t ht k lam N
          (hN₀ N hN).1 (hN₀ N hN).2 (μ.map T) hT (T ∘ Prod.snd)
          (mT.comp measurable_snd) hHN (fun ω r => B' N r ω)
          (hmB' N) (hB' N) (hiB' N) hi
      refine ⟨A, mA, hA, Q, hQ, hQmap, U, mU, fun _ ω => ?_, fun _ => hlaw⟩
      simpa only [T, Function.comp_apply, sheInvarInverseRescaling_projection] using hU ω
    · obtain ⟨Q, hQ, hQmap⟩ := supported_subtype_law R Set.univ MeasurableSet.univ
        (ae_of_all _ fun _ => Set.mem_univ _)
      exact ⟨Set.univ, MeasurableSet.univ, measure_univ, Q, hQ, hQmap,
        fun _ => 0, measurable_const, fun hn => (hN hn).elim, fun hn => (hN hn).elim⟩
  choose A mA hA Q hQ hQmap U mU hU hlaw using hpre
  -- Admissible horizon data and the lifted Green field give the continuous limit.
  have hdata := hsnd.quasiMeasurePreserving.ae
    (she_horizon_exponential_data_core β μ hμ k lam).2.2
  obtain ⟨T, mT, hT, V, mV, hV, _⟩ :=
    exists_normalized_she_boundary_readout R W' hW' Z' hZ'
      (horizonExpProjection β lam.1 ∘ Prod.snd)
      ((measurable_horizonExpProjection β lam.1).comp measurable_snd) hdata β t ht
  -- Intersect the countable prelimit events with the one SHE event.
  let S := T ∩ ⋂ N : ℕ+, A N
  have mS : MeasurableSet S := mT.inter (MeasurableSet.iInter mA)
  have hfull : ∀ᵐ ω ∂ R, ω ∈ S := by
    have hlate : ∀ᵐ ω ∂ R, ∀ N : ℕ+, ω ∈ A N := ae_all_iff.mpr fun N =>
      (mem_ae_iff_prob_eq_one (mA N)).mpr (hA N)
    filter_upwards [ae_iff.mpr hT, hlate] with ω hω hl
    exact ⟨hω, Set.mem_iInter.mpr hl⟩
  obtain ⟨PS, hPS, hPSmap⟩ := supported_subtype_law R S mS hfull
  let : IsProbabilityMeasure PS := hPS
  let inc (N : ℕ+) (ω : S) : A N := ⟨ω.1, Set.mem_iInter.mp ω.2.2 N⟩
  let lim (ω : S) : T := ⟨ω.1, ω.2.1⟩
  have mi (N : ℕ+) : Measurable (inc N) := measurable_subtype_coe.subtype_mk
  have ml : Measurable lim := measurable_subtype_coe.subtype_mk
  refine ⟨N₀, S, mS, (mem_ae_iff_prob_eq_one mS).mp hfull,
    ⟨PS, hPS⟩, hPSmap, fun N => U N ∘ inc N, V ∘ lim,
    fun N => (mU N).comp (mi N), mV.comp ml,
    fun ω N hn => hU N hn (inc N ω), fun ω => hV (lim ω), ?_⟩
  intro N hn
  have hp := she_invar_full_inclusion (mA N)
    (fun _ h => Set.mem_iInter.mp h.2 N) PS (Q N) hPSmap (hQmap N)
  have hid : IdentDistrib (inc N) id PS (Q N) :=
    ⟨(mi N).aemeasurable, measurable_id.aemeasurable,
      by simpa only [Measure.map_id] using hp.map_eq⟩
  exact (hid.comp (mU N)).trans (hlaw N hn)

end KPZHorizon

end
