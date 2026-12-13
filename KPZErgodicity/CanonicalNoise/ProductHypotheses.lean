module

public import GreensCDRP.CanonicalNoise.ProductCovariances
public import HermiteSobolev.Mixing.Generators
public import HermiteSobolev.Frozen.ProbabilitySpace.SatisfiesProbabilitySpaceHypotheses

/-! # Probability hypotheses on the completed product

The noise field consists of first-coordinate Borel events augmented by ambient
null events. Factor mixing therefore gives mixing on its trim for both shifts
and shears, as required in `sec:WNsetting`, `S7`, `S9`, and `prop:mixing`.
-/

@[expose] public noncomputable section

open MeasureTheory Filter HermiteSobolev
open scoped Topology
attribute [local instance_reducible] NullMeasurableSpace

namespace KPZErgodicity

private theorem preserving_trim {Ω : Type*} [m₀ : MeasurableSpace Ω]
    (P : Measure Ω) (m : MeasurableSpace Ω) (hm : m ≤ m₀)
    (T : Ω → Ω) (hT : @MeasurePreserving Ω Ω m₀ m₀ T P P)
    (hTm : @Measurable Ω Ω m m T) :
    @MeasurePreserving Ω Ω m m T (P.trim hm) (P.trim hm) := by
  refine ⟨hTm, ?_⟩
  apply Measure.ext
  intro A hA
  rw [Measure.map_apply hTm hA, trim_measurableSet_eq hm (hTm hA),
    trim_measurableSet_eq hm hA]
  let : MeasurableSpace Ω := m₀
  exact hT.measure_preimage (hm A hA).nullMeasurableSet

private theorem null_augmented_measurable {Ω : Type*} [m₀ : MeasurableSpace Ω]
    (P : Measure Ω) (m : MeasurableSpace Ω) (T : Ω → Ω)
    (hT : @MeasurePreserving Ω Ω m₀ m₀ T P P) (hTm : @Measurable Ω Ω m m T) :
    @Measurable Ω Ω (m ⊔ @nullSigma Ω m₀ P) (m ⊔ @nullSigma Ω m₀ P) T := by
  -- Preimages preserve the base field and the ambient measurable null events.
  apply Measurable.of_le_map
  refine sup_le hTm.sup_of_left.le_map ?_
  apply MeasurableSpace.generateFrom_le
  intro N hN
  have hnull : P (T ⁻¹' N) = 0 := by
    let : MeasurableSpace Ω := m₀
    exact (hT.measure_preimage hN.1.nullMeasurableSet).trans hN.2
  have hpre : @MeasurableSet Ω m₀ (T ⁻¹' N) := by
    let : MeasurableSpace Ω := m₀
    exact hT.measurable hN.1
  exact (show @nullSigma Ω m₀ P ≤ m ⊔ @nullSigma Ω m₀ P from le_sup_right) _
    (MeasurableSpace.measurableSet_generateFrom ⟨hpre, hnull⟩)

private theorem factor_mixing_trim
    {Ω E : Type*} [m₀ : MeasurableSpace Ω] [mE : MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] (ν : Measure E)
    (F : Ω → E) (hF : MeasurePreserving F P ν)
    (T : Ω → Ω) (t : E → E) (hT : MeasurePreserving T P P)
    (ht : Measurable t) (hcomm : Function.Semiconj F T t)
    (hmix : ∀ A B : Set E, MeasurableSet A → MeasurableSet B →
      Tendsto (fun n : ℕ => ν (A ∩ (t^[n]) ⁻¹' B)) atTop (𝓝 (ν A * ν B)))
    (hm : mE.comap F ⊔ nullSigma P ≤ m₀) :
    @IsStronglyMixing Ω (mE.comap F ⊔ nullSigma P) (P.trim hm) T := by
  -- The action preserves the null-augmented factor field and its trimmed law.
  have hbase : @Measurable Ω Ω (mE.comap F) (mE.comap F) T := by
    rintro _ ⟨B, hB, rfl⟩
    refine ⟨t ⁻¹' B, ht hB, ?_⟩
    ext ω
    exact Iff.of_eq (congrArg (fun x => x ∈ B) (hcomm ω).symm)
  have hTm := null_augmented_measurable P (mE.comap F) T hT hbase
  have hpres := preserving_trim P _ hm T hT hTm
  have hprob : @IsProbabilityMeasure Ω (mE.comap F ⊔ nullSigma P) (P.trim hm) :=
    ⟨by rw [trim_measurableSet_eq hm MeasurableSet.univ, measure_univ]⟩
  refine ⟨hprob, hpres, ?_⟩
  intro A B hA hB
  -- Replace both events by first-coordinate events modulo ambient null sets.
  obtain ⟨A₀, hA₀, heA⟩ := null_augmented_event_representative P (mE.comap F)
    hF.measurable.comap_le A hA
  obtain ⟨B₀, hB₀, heB⟩ := null_augmented_event_representative P (mE.comap F)
    hF.measurable.comap_le B hB
  obtain ⟨C, hC, rfl⟩ := hA₀
  obtain ⟨D, hD, rfl⟩ := hB₀
  have hmassA : P.trim hm A = ν C :=
    (trim_measurableSet_eq hm hA).trans ((measure_congr heA).trans
      (hF.measure_preimage hC.nullMeasurableSet))
  have hmassB : P.trim hm B = ν D :=
    (trim_measurableSet_eq hm hB).trans ((measure_congr heB).trans
      (hF.measure_preimage hD.nullMeasurableSet))
  have hmass (n : ℕ) : P.trim hm (A ∩ (T^[n]) ⁻¹' B) =
      ν (C ∩ (t^[n]) ⁻¹' D) := by
    have hpre : @MeasurableSet Ω (mE.comap F ⊔ nullSigma P) ((T^[n]) ⁻¹' B) := by
      let : MeasurableSpace Ω := mE.comap F ⊔ nullSigma P
      exact (hpres.iterate n).measurable hB
    rw [trim_measurableSet_eq hm
      (@MeasurableSet.inter Ω (mE.comap F ⊔ nullSigma P) _ _ hA hpre)]
    have he := heA.inter ((hT.iterate n).quasiMeasurePreserving.preimage_ae_eq heB)
    rw [measure_congr he]
    have heq : F ⁻¹' C ∩ (T^[n]) ⁻¹' (F ⁻¹' D) =
        F ⁻¹' (C ∩ (t^[n]) ⁻¹' D) := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_preimage, (hcomm.iterate_right n) ω]
    rw [heq]
    exact hF.measure_preimage (hC.inter ((ht.iterate n) hD)).nullMeasurableSet
  -- The intersection probabilities are exactly the factor probabilities.
  simp_rw [hmass, hmassA, hmassB]
  exact hmix C D hC hD

private theorem mixing_trim_congr {Ω : Type*} [m₀ : MeasurableSpace Ω]
    (P : Measure Ω) (m n : MeasurableSpace Ω) (hm : m ≤ m₀) (hn : n ≤ m₀)
    (heq : m = n) (T : Ω → Ω)
    (h : @IsStronglyMixing Ω m (P.trim hm) T) :
    @IsStronglyMixing Ω n (P.trim hn) T := by
  subst n
  exact h

/-- The completed canonical product satisfies the probability-space assumptions
of `sec:WNsetting`, including `S7`, `S9`, and both clauses of `prop:mixing`. -/
theorem canonical_product_probability_hypotheses
    (ι : HermiteSobolev.Inclusion)
    (U : HermiteSobolev.L2Actions)
    (R : HermiteSobolev.TestActions ι U)
    (μ : HermiteSobolev.CanonicalMeasure ι)
    (W : HermiteSobolev.L2 → HermiteSobolev.HDual → ℝ)
    (G : HermiteSobolev.Symmetry →
      HermiteSobolev.HDual ≃L[ℝ] HermiteSobolev.HDual)
    (hW : HermiteSobolev.IsWhiteNoise μ.val W)
    (hrecall : ∀ (f : HermiteSobolev.H) (φ : HermiteSobolev.HDual),
      W (ι.val f) φ = HermiteSobolev.evaluation f φ)
    (hG : ∀ q, (G q).toContinuousLinearMap =
      HermiteSobolev.dualSymmetry R q)
    {Ξ : Type*} [TopologicalSpace Ξ] [MeasurableSpace Ξ]
    [BorelSpace Ξ] [PolishSpace Ξ]
    (Q : Measure Ξ) [IsProbabilityMeasure Q] :
    let P₀ := μ.val.prod Q
    letI : MeasurableSpace (HermiteSobolev.HDual × Ξ) :=
      inferInstanceAs
        (MeasurableSpace (NullMeasurableSpace
          (HermiteSobolev.HDual × Ξ) P₀))
    HermiteSobolev.SatisfiesProbabilitySpaceHypotheses
      (Ω := HermiteSobolev.HDual × Ξ)
      P₀.completion (fun f ω => W f ω.1) U
      (fun q => (G q).toHomeomorph.prodCongr (Homeomorph.refl Ξ)) := by
  let : IsProbabilityMeasure μ.val := μ.property.1
  let : PolishSpace HDual := polishSpace_HDual
  let P₀ := μ.val.prod Q
  have hle : (inferInstance : MeasurableSpace (HDual × Ξ)) ≤
      (inferInstance : MeasurableSpace (NullMeasurableSpace (HDual × Ξ) P₀)) :=
    fun _ hs => hs.nullMeasurableSet
  have hborel : borel (HDual × Ξ) ≤ (inferInstance : MeasurableSpace (HDual × Ξ)) :=
    OpensMeasurableSpace.borel_le
  let K (q : Symmetry) := (G q).toHomeomorph.prodCongr (Homeomorph.refl Ξ)
  -- Every element of the generated product group acts on the first factor alone.
  have hgroup (k : (HDual × Ξ) ≃ₜ (HDual × Ξ)) (hk : k ∈ symmetryGroup K) :
      ∃ g ∈ symmetryGroup (fun q => (G q).toHomeomorph),
        k = g.prodCongr (Homeomorph.refl Ξ) := by
    induction hk using Subgroup.closure_induction with
    | mem k hk =>
      obtain ⟨q, rfl⟩ := hk
      exact ⟨(G q).toHomeomorph, Subgroup.subset_closure ⟨q, rfl⟩, rfl⟩
    | one => exact ⟨1, Subgroup.one_mem _, rfl⟩
    | mul a b _ _ ha hb =>
      obtain ⟨g, hg, rfl⟩ := ha
      obtain ⟨h, hh, rfl⟩ := hb
      exact ⟨g * h, Subgroup.mul_mem _ hg hh, by ext ω <;> rfl⟩
    | inv a _ ha =>
      obtain ⟨g, hg, rfl⟩ := ha
      exact ⟨g⁻¹, Subgroup.inv_mem _ hg, by ext ω <;> rfl⟩
  have hbpres (k : (HDual × Ξ) ≃ₜ (HDual × Ξ)) (hk : k ∈ symmetryGroup K) :
      MeasurePreserving k P₀ P₀ := by
    obtain ⟨g, hg, rfl⟩ := hgroup k hk
    exact (generated_dual_group_measurePreserving ι U R μ G hG g hg).prod
      (MeasurePreserving.id Q)
  have hfst : MeasurePreserving Prod.fst P₀ μ.val := measurePreserving_fst
  have hmix := canonical_generator_mixing ι U R μ G hG
  have hS9 := white_noise_symmetry ι U R μ W hW hrecall G hG
  have hWpc := GaussianAnalysis.isIsonormalProcess_completion P₀
    (fun f ω => W f ω.1)
    (GaussianAnalysis.isIsonormalProcess_comp_measurePreserving hfst
      ((GreensCDRP.hermiteSobolev_isIsonormalProcess_iff μ.val W).mp hW))
  have hpresc (k : (HDual × Ξ) ≃ₜ (HDual × Ξ)) (hk : k ∈ symmetryGroup K) :=
    HermiteSobolev.MeasurePreserving.completion' (hbpres k hk)
  have hfactorc : @Measurable (HDual × Ξ) HDual
      (inferInstance : MeasurableSpace (NullMeasurableSpace (HDual × Ξ) P₀))
      instMeasurableSpaceHDual Prod.fst := hfst.measurable.mono hle le_rfl
  have hfstmap := (map_completion_of_measurable P₀ hfst.measurable).trans hfst.map_eq
  have hS9c (q : Symmetry) (f : L2) := hfst.quasiMeasurePreserving.ae (hS9 q f)
  let : MeasurableSpace (HDual × Ξ) :=
    inferInstanceAs (MeasurableSpace (NullMeasurableSpace (HDual × Ξ) P₀))
  let P : Measure (HDual × Ξ) := P₀.completion
  have hpres (k : (HDual × Ξ) ≃ₜ (HDual × Ξ)) (hk : k ∈ symmetryGroup K) :
      MeasurePreserving k P P := hpresc k hk
  -- Exact recall and basis generation identify the whole product noise field.
  have hnoise : noiseSigma P (fun f ω => W f ω.1) =
      MeasurableSpace.comap Prod.fst (borel HDual) ⊔ nullSigma P := by
    apply le_antisymm
    · apply sup_le _ le_sup_right
      apply iSup_le
      intro f
      have heq : (fun ω : HDual × Ξ => W f ω.1) = W f ∘ Prod.fst := rfl
      exact (MeasurableSpace.comap_le_comap_of_eq_comp (W f) (hW.1 f) heq).trans
        le_sup_left
    · apply sup_le _ le_sup_right
      rw [borel_HDual_eq_iSup_evaluation, MeasurableSpace.comap_iSup]
      apply iSup_le
      intro i
      have heq : (fun φ : HDual => φ (sobolevBasis i)) ∘
          (Prod.fst : HDual × Ξ → HDual) =
          (fun ω => W (ι.val (sobolevBasis i)) ω.1) := by
        funext ω
        exact (hrecall (sobolevBasis i) ω.1).symm
      rw [MeasurableSpace.comap_comp, heq]
      exact (le_iSup (fun f : L2 => MeasurableSpace.comap
        (fun ω : HDual × Ξ => W f ω.1) (borel ℝ)) _).trans le_sup_left
  have hfactor : @Measurable (HDual × Ξ) HDual _ instMeasurableSpaceHDual Prod.fst :=
    hfactorc
  have hFW : noiseSigma P (fun f ω => W f ω.1) ≤ ‹MeasurableSpace (HDual × Ξ)› := by
    rw [hnoise]
    exact sup_le hfactor.comap_le (MeasurableSpace.generateFrom_le fun _ hs => hs.1)
  have hfstc : MeasurePreserving Prod.fst P μ.val := by
    exact ⟨hfactor, hfstmap⟩
  have hprob : IsProbabilityMeasure P := ⟨(inferInstance : IsProbabilityMeasure P₀).measure_univ⟩
  have hcomplete : P.IsComplete := Measure.completion.isComplete P₀
  refine ⟨inferInstance, hborel.trans hle, hcomplete, hprob,
    (GreensCDRP.hermiteSobolev_isIsonormalProcess_iff P _).mpr hWpc,
    hpres, ?_, hFW, ?_, ?_, ?_⟩
  · -- Pull back the generic S9 event before completion.
    intro q f
    exact hS9c q f
  · -- Generated symmetries preserve the factor field and ambient null events.
    intro k hk
    obtain ⟨g, hg, rfl⟩ := hgroup k hk
    have hbase : @Measurable (HDual × Ξ) (HDual × Ξ)
        ((borel HDual).comap Prod.fst) ((borel HDual).comap Prod.fst)
        (g.prodCongr (Homeomorph.refl Ξ)) := by
      rintro _ ⟨A, hA, rfl⟩
      exact ⟨g ⁻¹' A, g.continuous.measurable hA, rfl⟩
    have hkm := null_augmented_measurable P _ _
      (hpres _ (by simpa only [K] using hk)) hbase
    have hkn : @Measurable (HDual × Ξ) (HDual × Ξ)
        (noiseSigma P (fun f ω => W f ω.1))
        (noiseSigma P (fun f ω => W f ω.1)) (g.prodCongr (Homeomorph.refl Ξ)) := by
      rw [hnoise]
      exact hkm
    exact preserving_trim P _ hFW _ (hpres _ hk) hkn
  · -- Transfer nonzero shift mixing to the trimmed noise field.
    intro s y hsy
    have hm := factor_mixing_trim P μ.val Prod.fst hfstc (K (.shift s y))
      (G (.shift s y)) (hpres _ (Subgroup.subset_closure ⟨_, rfl⟩))
      (G (.shift s y)).continuous.measurable (fun _ => rfl)
      (fun A B hA hB => (hmix.1 s y hsy).2.2 A B
        hA.nullMeasurableSet hB.nullMeasurableSet)
      (hnoise ▸ hFW)
    exact mixing_trim_congr P _ _ (hnoise ▸ hFW) hFW hnoise.symm _ hm
  · -- The same factor transfer applies to every nonzero-slope shear.
    intro s a ha
    have hm := factor_mixing_trim P μ.val Prod.fst hfstc (K (.shear s a))
      (G (.shear s a)) (hpres _ (Subgroup.subset_closure ⟨_, rfl⟩))
      (G (.shear s a)).continuous.measurable (fun _ => rfl)
      (fun A B hA hB => (hmix.2 s a ha).2.2 A B
        hA.nullMeasurableSet hB.nullMeasurableSet)
      (hnoise ▸ hFW)
    exact mixing_trim_congr P _ _ (hnoise ▸ hFW) hFW hnoise.symm _ hm

end KPZErgodicity
