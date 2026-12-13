module

public import KPZErgodicity.AppendixE.Provider.SynchronizationImpliesUniquenessOn
public import PathLaws.Measure.ProbabilityWeakBorel
public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.Probability.Kernel.CompProdEqIff
public import Mathlib.Probability.Kernel.Composition.Prod

@[expose] public section

/-! Conditional laws on the full noise field for the repaired proof of `syn=>uniq`. -/

namespace KPZErgodicity.AppendixE.Synchronization

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

/-- Noise shifts preserve the full conditioning field in `app:RDS`. -/
theorem noise_shift_measurable
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {𝔓 : Measure Ω}
    (B : WhiteNoiseBase 𝔓) (t : ℝ) :
    Measurable[B.noiseField, B.noiseField] (B.theta t) := by
  apply measurable_iff_comap_le.mpr
  change MeasurableSpace.comap (B.theta t) (B.slab ⊥ ⊤) ≤ B.slab ⊥ ⊤
  rw [B.slab_shift]
  simp only [EReal.bot_add, EReal.top_add_coe]
  exact le_rfl

/-- The law of the identity into the noise field is shift invariant (`app:RDS`). -/
theorem noise_shift_preserving
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {𝔓 : Measure Ω}
    (B : WhiteNoiseBase 𝔓) (t : ℝ) :
    @MeasurePreserving Ω Ω B.noiseField B.noiseField (B.theta t)
      (@Measure.map Ω Ω mΩ B.noiseField id 𝔓)
      (@Measure.map Ω Ω mΩ B.noiseField id 𝔓) := by
  have hi : Measurable[mΩ, B.noiseField] (id : Ω → Ω) :=
    measurable_id.mono le_rfl (B.slab_le ⊥ ⊤)
  refine @MeasurePreserving.mk Ω Ω B.noiseField B.noiseField
    (B.theta t) _ _ (noise_shift_measurable B t) ?_
  rw [Measure.map_map (mα := mΩ) (mβ := B.noiseField) (mγ := B.noiseField)
    (noise_shift_measurable B t) hi]
  change @Measure.map Ω Ω mΩ B.noiseField (B.theta t) 𝔓 = _
  rw [show (B.theta t) = id ∘ B.theta t from rfl,
    ← Measure.map_map hi (B.measure_preserving t).measurable,
    (B.measure_preserving t).map_eq]

/-- Conditioning an ambient invariant graph on the noise gives the pullback covariance
of `syn=>uniq`, step 2. The conditional law is obtained from `condDistrib g id`. -/
theorem exists_noise_conditional_kernel
    {Ω X : Type*} [mΩ : MeasurableSpace Ω] [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] [PolishSpace X] [Nonempty X]
    {𝔓 : Measure Ω} [IsProbabilityMeasure 𝔓] {B : WhiteNoiseBase 𝔓}
    (D : Cocycle (X := X) B) (g : Ω → X) (hg : D.is_invariant_graph g) :
    ∃ κ : @Kernel Ω X B.noiseField inferInstance,
      IsMarkovKernel κ ∧
      @Measure.map Ω (Ω × X) mΩ (B.noiseField.prod inferInstance)
        (fun ω => (ω, g ω)) 𝔓 =
        (@Measure.map Ω Ω mΩ B.noiseField id 𝔓) ⊗ₘ κ ∧
      ∀ t : ℝ≥0, 0 < t → ∀ᵐ ω ∂𝔓,
        κ ω = (κ (B.theta (-(t : ℝ)) ω)).map
          (D.phi t (B.theta (-(t : ℝ)) ω)) := by
  have hi : Measurable[mΩ, B.noiseField] (id : Ω → Ω) :=
    measurable_id.mono le_rfl (B.slab_le ⊥ ⊤)
  let μ : @Measure Ω B.noiseField := @Measure.map Ω Ω mΩ B.noiseField id 𝔓
  let κ : @Kernel Ω X B.noiseField inferInstance :=
    @condDistrib Ω Ω X inferInstance inferInstance inferInstance mΩ B.noiseField g id 𝔓 inferInstance
  have hpair : Measurable[mΩ, B.noiseField.prod inferInstance]
      (fun ω => (ω, g ω)) := hi.prodMk hg.1
  have hdis : @Measure.map Ω (Ω × X) mΩ (B.noiseField.prod inferInstance)
      (fun ω => (ω, g ω)) 𝔓 = μ ⊗ₘ κ :=
    (compProd_map_condDistrib (mβ := B.noiseField) (@Measurable.aemeasurable Ω Ω mΩ B.noiseField id 𝔓 hi) hg.1.aemeasurable).symm
  refine ⟨κ, inferInstance, hdis, ?_⟩
  intro t ht
  have hphi : Measurable[B.noiseField.prod inferInstance]
      (fun z : Ω × X => D.phi t z.1 z.2) :=
    (D.phi_measurable t).mono
      (sup_le_sup (MeasurableSpace.comap_mono
        (B.slab_mono ⊥ ⊤ 0 (t : ℝ) bot_le le_top)) le_rfl) le_rfl
  have hskew : Measurable[B.noiseField.prod inferInstance,
      B.noiseField.prod inferInstance]
      (fun z : Ω × X => (B.theta (t : ℝ) z.1, D.phi t z.1 z.2)) :=
    ((noise_shift_measurable B _).comp measurable_fst).prodMk hphi
  have hinv (ω : Ω) : B.theta (-(t : ℝ)) (B.theta (t : ℝ) ω) = ω := by
    rw [← B.theta_add, neg_add_cancel, B.theta_zero]
  let L : @Kernel Ω X B.noiseField inferInstance :=
    ((Kernel.id ×ₖ κ).map (fun z : Ω × X => D.phi t z.1 z.2)).comap
      (B.theta (-(t : ℝ))) (noise_shift_measurable B _)
  have hL (ω : Ω) : L ω =
      (κ (B.theta (-(t : ℝ)) ω)).map (D.phi t (B.theta (-(t : ℝ)) ω)) := by
    ext s hs
    rw [Kernel.comap_apply, Kernel.map_apply' _ hphi _ hs,
      Kernel.id_prod_apply' _ _ (hphi hs)]
    exact (Measure.map_apply (hphi.comp measurable_prodMk_left) hs).symm
  -- Invariance of g makes its joint noise-state law invariant under the skew map.
  have hρinv : @Measure.map (Ω × X) (Ω × X)
      (B.noiseField.prod inferInstance) (B.noiseField.prod inferInstance)
      (fun z : Ω × X => (B.theta (t : ℝ) z.1, D.phi t z.1 z.2))
      (μ ⊗ₘ κ) = μ ⊗ₘ κ := by
    rw [← hdis, Measure.map_map hskew hpair]
    have heq : (fun ω => (B.theta (t : ℝ) ω, D.phi t ω (g ω))) =ᵐ[𝔓]
        (fun ω => (B.theta (t : ℝ) ω, g (B.theta (t : ℝ) ω))) := by
      filter_upwards [hg.2 t ht] with ω hω using congrArg (Prod.mk _) hω
    change @Measure.map Ω (Ω × X) mΩ (B.noiseField.prod inferInstance)
      (fun ω => (B.theta (t : ℝ) ω, D.phi t ω (g ω))) 𝔓 = _
    rw [Measure.map_congr heq]
    change @Measure.map Ω (Ω × X) mΩ (B.noiseField.prod inferInstance)
      ((fun ω => (ω, g ω)) ∘ B.theta (t : ℝ)) 𝔓 = _
    rw [← Measure.map_map hpair (B.measure_preserving _).measurable,
      (B.measure_preserving _).map_eq]
  -- Transport the disintegration by the invertible, measure-preserving noise shift.
  have htransport : @Measure.map (Ω × X) (Ω × X)
      (B.noiseField.prod inferInstance) (B.noiseField.prod inferInstance)
      (fun z : Ω × X => (B.theta (t : ℝ) z.1, D.phi t z.1 z.2))
      (μ ⊗ₘ κ) = μ ⊗ₘ L := by
    apply @Measure.ext (Ω × X) (B.noiseField.prod inferInstance)
    intro s hs
    rw [Measure.map_apply hskew hs, Measure.compProd_apply (hskew hs),
      Measure.compProd_apply hs]
    have hm := Kernel.measurable_kernel_prodMk_left (κ := L) hs
    rw [← @MeasurePreserving.lintegral_comp Ω Ω B.noiseField B.noiseField μ μ
      (B.theta (t : ℝ)) (noise_shift_preserving B (t : ℝ)) _ hm]
    apply lintegral_congr
    intro ω
    rw [hL, hinv, Measure.map_apply (f := D.phi t ω)
      (hphi.comp measurable_prodMk_left) (measurable_prodMk_left hs)]
    rfl
  -- Uniqueness identifies whole conditional measures, and the identity map returns to ℙ.
  have heq : κ =ᵐ[μ] L :=
    Kernel.ae_eq_of_compProd_eq (hρinv.symm.trans htransport)
  filter_upwards [ae_of_ae_map (mβ := B.noiseField) (@Measurable.aemeasurable Ω Ω mΩ B.noiseField id 𝔓 hi) heq] with ω hω
  exact hω.trans (hL ω)

/-- Bounded convergence against each fixed basin probability gives the weak Dirac
limit used in the Baire step of `syn=>uniq`. -/
theorem maps_tendsto_dirac_of_synchronization
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (T : Set ℝ≥0) (ψ : ℝ≥0 → X → X) (hm : ∀ t, Measurable (ψ t))
    (q : ProbabilityMeasure X) (C₀ : Set X) (hC₀ : MeasurableSet C₀)
    (hq : (q : Measure X) C₀ = 1) (b : X)
    (hsync : ∀ x ∈ C₀, Tendsto (fun t => dist (ψ t x) b)
      (atTop ⊓ 𝓟 T) (𝓝 0)) :
    Tendsto (fun t => q.map (ψ t)) (atTop ⊓ 𝓟 T)
      (𝓝 (⟨Measure.dirac b, inferInstance⟩ : ProbabilityMeasure X)) := by
  have hCae : C₀ ∈ ae (q : Measure X) := by
    rw [mem_ae_iff, measure_compl hC₀ (by finiteness), hq]
    simp only [measure_univ, tsub_self]
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro F
  have hlim := tendsto_integral_filter_of_dominated_convergence
    (μ := (q : Measure X)) (l := atTop ⊓ 𝓟 T) (f := fun _ => F b)
    (fun _ => ‖F‖)
    (Eventually.of_forall (fun t =>
      (F.continuous.measurable.comp (hm t)).aestronglyMeasurable))
    (Eventually.of_forall (fun t => ae_of_all _ (fun x => F.norm_coe_le_norm (ψ t x))))
    (integrable_const _)
    (by
      filter_upwards [hCae] with x hx
      exact (F.continuous.tendsto b).comp
        (tendsto_iff_dist_tendsto_zero.mpr (hsync x hx)))
  change Tendsto (fun t => ∫ x, F x ∂((q : Measure X).map (ψ t)))
    (atTop ⊓ 𝓟 T) (𝓝 (∫ x, F x ∂Measure.dirac b))
  simp_rw [integral_map (hm _).aemeasurable F.continuous.measurable.aestronglyMeasurable]
  rw [integral_dirac]
  simpa only [Function.comp_def, integral_const, measureReal_def, measure_univ,
    ENNReal.toReal_one, one_smul] using hlim

/-- A noise conditional law concentrated on a noise-measurable graph forces the
original ambient graph to equal it almost surely (`syn=>uniq`, step 4). -/
theorem graph_eq_of_noise_conditional_dirac
    {Ω X : Type*} [mΩ : MeasurableSpace Ω] [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] {𝔓 : Measure Ω} [IsProbabilityMeasure 𝔓]
    {B : WhiteNoiseBase 𝔓} (g f : Ω → X) (hg : Measurable g)
    (hf : Measurable[B.noiseField] f)
    (κ : @Kernel Ω X B.noiseField inferInstance) [IsMarkovKernel κ]
    (hdis : @Measure.map Ω (Ω × X) mΩ (B.noiseField.prod inferInstance)
      (fun ω => (ω, g ω)) 𝔓 =
      (@Measure.map Ω Ω mΩ B.noiseField id 𝔓) ⊗ₘ κ)
    (hdirac : ∀ᵐ ω ∂(@Measure.map Ω Ω mΩ B.noiseField id 𝔓),
      κ ω = Measure.dirac (f ω)) : g =ᵐ[𝔓] f := by
  have hi : Measurable[mΩ, B.noiseField] (id : Ω → Ω) :=
    measurable_id.mono le_rfl (B.slab_le ⊥ ⊤)
  let μ : @Measure Ω B.noiseField := @Measure.map Ω Ω mΩ B.noiseField id 𝔓
  let A : Set (Ω × X) := {z | z.2 = f z.1}
  have hA : MeasurableSet[B.noiseField.prod inferInstance] A :=
    measurableSet_eq_fun measurable_snd (hf.comp measurable_fst)
  have heq : κ =ᵐ[μ] Kernel.deterministic f hf := by
    filter_upwards [hdirac] with ω hω
    exact hω
  have hzero : (@Measure.map Ω (Ω × X) mΩ (B.noiseField.prod inferInstance)
      (fun ω => (ω, g ω)) 𝔓) Aᶜ = 0 := by
    rw [hdis, Measure.compProd_congr heq, Measure.compProd_deterministic hf,
      Measure.map_apply (f := fun ω => (ω, f ω)) (measurable_id.prodMk hf) hA.compl]
    have hempty : (fun ω => (ω, f ω)) ⁻¹' Aᶜ = ∅ := by
      ext ω
      simp only [A, mem_preimage, mem_compl_iff, mem_ofPred_eq, not_true_eq_false,
        mem_empty_iff_false]
    rw [hempty, measure_empty]
  rw [Measure.map_apply (f := fun ω => (ω, g ω)) (hi.prodMk hg) hA.compl] at hzero
  exact hzero

/-- The scalar-test form of the Baire step in `syn=>uniq` follows from the existing
vector-valued theorem by adjoining one real coordinate. -/
theorem zero_of_dense_tail_scalar_tests
    {Y : Type*} [MetricSpace Y] [CompleteSpace Y] [SecondCountableTopology Y]
    (K : Set Y) (hK : IsCompact K) (hKne : K.Nonempty)
    (T : Set ℝ≥0) (H : ℝ≥0 → Y → ℝ) (u : ℝ≥0 → Y) (c : ℝ)
    (hvisits : ∀ U ∈ TopologicalSpace.countableBasis Y, (K ∩ U).Nonempty →
      ∀ N : ℕ, ∃ t ∈ T, (N : ℝ≥0) ≤ t ∧ u t ∈ K ∩ U)
    (hconst : ∀ t ∈ T, H t (u t) = c)
    (hcont : ∀ t ∈ T, Continuous (H t))
    (hlim : ∀ q ∈ K, Tendsto (fun t => H t q) (atTop ⊓ 𝓟 T) (𝓝 0)) : c = 0 := by
  obtain ⟨q₀, hq₀⟩ := hKne
  let e : Y → Y × ℝ := fun q => (q, 0)
  have he : Continuous e := continuous_id.prodMk continuous_const
  have hvisit : ∀ U ∈ TopologicalSpace.countableBasis (Y × ℝ),
      ((e '' K) ∩ U).Nonempty → ∀ N : ℕ, ∃ t ∈ T,
        (N : ℝ≥0) ≤ t ∧ e (u t) ∈ (e '' K) ∩ U := by
    intro U hU ⟨z, ⟨q, hq, hqz⟩, hzU⟩ N
    have hqU : q ∈ e ⁻¹' U := by
      change e q ∈ U
      rw [hqz]
      exact hzU
    have hUopen : IsOpen (e ⁻¹' U) :=
      (TopologicalSpace.isOpen_of_mem_countableBasis hU).preimage he
    obtain ⟨V, hV, hqV, hVU⟩ :=
      (TopologicalSpace.isBasis_countableBasis Y).exists_subset_of_mem_open hqU hUopen
    obtain ⟨t, ht, htN, htu⟩ := hvisits V hV ⟨q, hq, hqV⟩ N
    exact ⟨t, ht, htN, ⟨⟨u t, htu.1, rfl⟩, hVU htu.2⟩⟩
  have heq : (q₀, c) = (q₀, (0 : ℝ)) := by
    apply RandomDynamicalSystems.eq_of_dense_tail_visits (e '' K) (hK.image he)
      ⟨e q₀, q₀, hq₀, rfl⟩ T (fun t z => (q₀, H t z.1))
      (fun t => e (u t)) (q₀, c) (q₀, 0) hvisit
    · intro t ht
      exact congrArg (Prod.mk q₀) (hconst t ht)
    · intro t ht
      exact continuous_const.prodMk ((hcont t ht).comp continuous_fst)
    · rintro z ⟨q, hq, rfl⟩
      have hd := tendsto_iff_dist_tendsto_zero.mp (hlim q hq)
      simpa only [e, Prod.dist_eq, dist_self, max_eq_right dist_nonneg] using hd
  exact congrArg Prod.snd heq

end KPZErgodicity.AppendixE.Synchronization

end
