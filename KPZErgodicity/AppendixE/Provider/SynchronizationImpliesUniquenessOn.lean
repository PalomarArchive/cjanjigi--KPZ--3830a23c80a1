module

public import KPZErgodicity.Frozen.AppendixE.WhiteNoiseBaseNoiseField
public import KPZErgodicity.Frozen.AppendixE.WhiteNoiseBaseHasSampledVisitsOn
public import KPZErgodicity.Frozen.AppendixE.CocycleIsStationary
public import KPZErgodicity.Frozen.AppendixE.CocycleIsInvariantGraph
public import KPZErgodicity.Frozen.AppendixE.IsMarkovianGraph
public import KPZErgodicity.Frozen.AppendixE.CocyclePullbackSynchronizesOn
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import KPZErgodicity.AppendixE.PullbackMeasurability
public import PathLaws.Measure.CompactSupport
public import RandomDynamicalSystems.Synchronization

/-! Past measurability, the stationary law and uniqueness from sampled visits (`syn=>uniq`). -/

@[expose] public section

namespace KPZErgodicity.AppendixE.Synchronization

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

variable {Ω X : Type*} [mΩ : MeasurableSpace Ω]
variable [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
variable {𝔓 : Measure Ω} [IsProbabilityMeasure 𝔓]
variable {B : WhiteNoiseBase 𝔓}

omit [BorelSpace X] [IsProbabilityMeasure 𝔓] in
/-- In `sync-aux`, the pullback at a fixed time reads only the past slab. -/
theorem pullback_measurable (D : Cocycle (X := X) B) (t : ℝ≥0) :
    Measurable[B.pastField.prod inferInstance]
      (fun z : Ω × X => D.phi t (B.theta (-(t : ℝ)) z.1) z.2) := by
  exact (pullback_phi_measurable D t).mono
    (sup_le_sup (MeasurableSpace.comap_mono
      (B.slab_mono _ _ _ _ bot_le le_rfl)) le_rfl) le_rfl

/-- An unbounded sampling set in `sync-aux` supplies positive times diverging to infinity. -/
theorem exists_sampling_sequence (T : Set ℝ≥0) (hTu : ¬ BddAbove T) :
    ∃ τ : ℕ → ℝ≥0, (∀ n, τ n ∈ T ∧ 0 < τ n) ∧ Tendsto τ atTop atTop := by
  have hex (n : ℕ) : ∃ t ∈ T, (n : ℝ≥0) + 1 < t :=
    not_bddAbove_iff.mp hTu _
  choose τ hτT hτ using hex
  refine ⟨τ, fun n => ⟨hτT n, lt_trans (by positivity) (hτ n)⟩, ?_⟩
  exact tendsto_atTop_mono (fun n => (le_add_of_nonneg_right zero_le_one).trans
    (hτ n).le) (show Tendsto (fun n : ℕ => (n : ℝ≥0)) atTop atTop from
      tendsto_natCast_atTop_atTop)

/-- The deterministic-profile limit in `syn=>uniq` is measurable on the augmented past. -/
theorem past_measurable_of_synchronization [PolishSpace X]
    (D : Cocycle (X := X) B) (f : Ω → X) (hfm : Measurable f)
    (τ : ℕ → ℝ≥0) (hτ : Tendsto τ atTop atTop)
    (T : Set ℝ≥0) (hτT : ∀ n, τ n ∈ T)
    (C₀ : Set X) (hCne : C₀.Nonempty) (Ω₀ : Set Ω)
    (hΩ₀ : MeasurableSet Ω₀) (h𝔓Ω₀ : 𝔓 Ω₀ = 1)
    (hsync : D.pullback_synchronizes_on T C₀ Ω₀ f) : is_markovian_graph B f := by
  classical
  obtain ⟨x₀, hx₀⟩ := hCne
  have hnull : 𝔓 Ω₀ᶜ = 0 := by rw [measure_compl hΩ₀ (by finiteness), h𝔓Ω₀]; simp
  have hΩpast : MeasurableSet[B.pastField] Ω₀ :=
    compl_compl Ω₀ ▸ (B.slab_null ⊥ 0 Ω₀ᶜ bot_le hΩ₀.compl hnull).compl
  have hseq : Tendsto τ atTop (atTop ⊓ 𝓟 T) :=
    tendsto_inf.mpr ⟨hτ, tendsto_principal.mpr (Eventually.of_forall hτT)⟩
  -- Cut off on the exceptional null event to obtain a limit at every sample.
  have hlimit : Measurable[B.pastField] (Ω₀.piecewise f (fun _ => x₀)) := by
    apply @measurable_of_tendsto_metrizable Ω X B.pastField _ _ _ _
      (f := fun n => Ω₀.piecewise
        (fun ω => D.phi (τ n) (B.theta (-(τ n : ℝ)) ω) x₀) (fun _ => x₀))
    · intro n
      exact ((pullback_measurable D (τ n)).comp measurable_prodMk_right).piecewise
        hΩpast measurable_const
    · apply tendsto_pi_nhds.mpr
      intro ω
      by_cases hω : ω ∈ Ω₀
      · simp only [piecewise_eq_of_mem Ω₀ _ _ hω]
        exact tendsto_iff_dist_tendsto_zero.mpr ((hsync x₀ hx₀ ω hω).comp hseq)
      · simp only [piecewise_eq_of_notMem Ω₀ _ _ hω]
        exact tendsto_const_nhds
  -- Augmentation absorbs the original graph's values on the null complement.
  intro A hA
  have hsplit : f ⁻¹' A =
      ((Ω₀.piecewise f (fun _ => x₀)) ⁻¹' A ∩ Ω₀) ∪ (f ⁻¹' A ∩ Ω₀ᶜ) := by
    ext ω
    by_cases hω : ω ∈ Ω₀ <;> simp [hω]
  rw [hsplit]
  exact ((hlimit hA).inter hΩpast).union
    (B.slab_null ⊥ 0 _ bot_le ((hfm hA).inter hΩ₀.compl)
      (measure_mono_null inter_subset_right hnull))

/-- Independent initialization and bounded convergence identify the law in `syn=>uniq`. -/
theorem law_of_synchronization [PolishSpace X]
    (D : Cocycle (X := X) B) (P : ProbabilityMeasure X) (hP : D.is_stationary P)
    (f : Ω → X) (hfm : Measurable f)
    (τ : ℕ → ℝ≥0) (hτ : Tendsto τ atTop atTop) (hτpos : ∀ n, 0 < τ n)
    (T : Set ℝ≥0) (hτT : ∀ n, τ n ∈ T)
    (C₀ : Set X) (Ω₀ : Set Ω) (hC₀ : MeasurableSet C₀) (hΩ₀ : MeasurableSet Ω₀)
    (hPC₀ : (P : Measure X) C₀ = 1) (h𝔓Ω₀ : 𝔓 Ω₀ = 1)
    (hsync : D.pullback_synchronizes_on T C₀ Ω₀ f) : 𝔓.map f = (P : Measure X) := by
  have hm (t : ℝ≥0) : Measurable
      (fun z : Ω × X => D.phi t (B.theta (-(t : ℝ)) z.1) z.2) :=
    (pullback_measurable D t).mono
      (sup_le_sup (MeasurableSpace.comap_mono (B.slab_le ⊥ 0)) le_rfl) le_rfl
  have hΩae : Ω₀ ∈ ae 𝔓 := by
    rw [mem_ae_iff, measure_compl hΩ₀ (by finiteness), h𝔓Ω₀]
    simp only [measure_univ, tsub_self]
  have hCae : C₀ ∈ ae (P : Measure X) := by
    rw [mem_ae_iff, measure_compl hC₀ (by finiteness), hPC₀]
    simp only [measure_univ, tsub_self]
  have hseq : Tendsto τ atTop (atTop ⊓ 𝓟 T) :=
    tendsto_inf.mpr ⟨hτ, tendsto_principal.mpr (Eventually.of_forall hτT)⟩
  -- A shift of the independent noise coordinate preserves the product law.
  have hlaw (n : ℕ) :
      (𝔓.prod (P : Measure X)).map
        (fun z : Ω × X => D.phi (τ n) (B.theta (-(τ n : ℝ)) z.1) z.2) =
        (P : Measure X) := by
    have he : Measurable (fun z : Ω × X => D.phi (τ n) z.1 z.2) :=
      (D.phi_measurable (τ n)).mono
        (sup_le_sup (MeasurableSpace.comap_mono (B.slab_le _ _)) le_rfl) le_rfl
    have hshift := (B.measure_preserving (-(τ n : ℝ))).prod
      (MeasurePreserving.id (P : Measure X))
    rw [show (fun z : Ω × X => D.phi (τ n) (B.theta (-(τ n : ℝ)) z.1) z.2) =
      (fun z : Ω × X => D.phi (τ n) z.1 z.2) ∘
        Prod.map (B.theta (-(τ n : ℝ))) id from rfl,
      ← Measure.map_map he hshift.measurable, hshift.map_eq]
    exact congrArg ProbabilityMeasure.toMeasure (hP (τ n) (hτpos n))
  -- Test against bounded continuous functions before identifying the measures.
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro b
  have hlim : Tendsto
      (fun n => ∫ z : Ω × X,
        b (D.phi (τ n) (B.theta (-(τ n : ℝ)) z.1) z.2) ∂𝔓.prod (P : Measure X))
      atTop (𝓝 (∫ z : Ω × X, b (f z.1) ∂𝔓.prod (P : Measure X))) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => ‖b‖)
    · intro n
      exact (b.continuous.measurable.comp (hm (τ n))).aestronglyMeasurable
    · exact integrable_const _
    · intro n
      exact ae_of_all _ fun z => b.norm_coe_le_norm _
    · filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae hΩae,
        measurePreserving_snd.quasiMeasurePreserving.ae hCae] with z hzΩ hzC
      exact (b.continuous.tendsto (f z.1)).comp
        (tendsto_iff_dist_tendsto_zero.mpr ((hsync z.2 hzC z.1 hzΩ).comp hseq))
  have heq (n : ℕ) :
      (∫ z : Ω × X, b (D.phi (τ n) (B.theta (-(τ n : ℝ)) z.1) z.2)
        ∂𝔓.prod (P : Measure X)) = ∫ x, b x ∂(P : Measure X) := by
    rw [← integral_map (hm (τ n)).aemeasurable b.continuous.measurable.aestronglyMeasurable,
      hlaw n]
  simp_rw [heq] at hlim
  have hident := tendsto_nhds_unique hlim tendsto_const_nhds
  rw [integral_fun_fst (fun ω => b (f ω))] at hident
  simp only [measureReal_def, measure_univ, ENNReal.toReal_one, one_smul] at hident
  rw [integral_map hfm.aemeasurable b.continuous.measurable.aestronglyMeasurable]
  exact hident

omit [BorelSpace X] [IsProbabilityMeasure 𝔓] in
/-- Countably many fixed-time graph identities and continuity events suffice in `syn=>uniq`. -/
theorem pullback_graph_and_continuity
    (D : Cocycle (X := X) B) (g : Ω → X) (hg : D.is_invariant_graph g)
    (T : Set ℝ≥0) (hTc : T.Countable) :
    ∀ᵐ ω ∂𝔓, ∀ t ∈ T,
      D.phi t (B.theta (-(t : ℝ)) ω) (g (B.theta (-(t : ℝ)) ω)) = g ω ∧
      Continuous (D.phi t (B.theta (-(t : ℝ)) ω)) := by
  apply (ae_ball_iff hTc).mpr
  intro t _
  have hgraph : ∀ᵐ ω ∂𝔓,
      D.phi t (B.theta (-(t : ℝ)) ω) (g (B.theta (-(t : ℝ)) ω)) = g ω := by
    by_cases ht : t = 0
    · subst t
      exact ae_of_all _ fun ω => by
        simp only [NNReal.coe_zero, neg_zero, B.theta_zero, D.phi_zero]
    · have hpos : 0 < t := pos_iff_ne_zero.mpr ht
      filter_upwards [(B.measure_preserving (-(t : ℝ))).quasiMeasurePreserving.ae
        (hg.2 t hpos)] with ω hω
      simpa only [← B.theta_add, add_neg_cancel, B.theta_zero] using hω
  filter_upwards [hgraph,
    (B.measure_preserving (-(t : ℝ))).quasiMeasurePreserving.ae D.phi_continuous]
    with ω hω hcont
  exact ⟨hω, hcont.comp (continuous_const.prodMk continuous_id)⟩

end KPZErgodicity.AppendixE.Synchronization


namespace KPZErgodicity.AppendixE

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

/-- In `syn=>uniq`, synchronization gives a past-measurable graph with the stationary law.
Sampled visits and Baire identify every invariant competitor measurable for `𝒢`. -/
theorem synchronization_implies_uniqueness_on_provider
    {Ω : Type*} {X : Type*} [mΩ : MeasurableSpace Ω] [MetricSpace X] [CompleteSpace X]
    [MeasurableSpace X] [BorelSpace X] [PolishSpace X] [Nonempty X]
    {𝔓 : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure 𝔓]
    {B : KPZErgodicity.AppendixE.WhiteNoiseBase 𝔓} (D : Cocycle (X := X) B)
    (𝒢 : Set.Iic mΩ) (hnoise : B.noiseField ≤ 𝒢.1)
    (P : ProbabilityMeasure X) (hP : D.is_stationary P)
    (f : Ω → X) (hf : D.is_invariant_graph f)
    (T : Set ℝ≥0) (hTc : T.Countable) (hTu : ¬ BddAbove T)
    (hvisits : B.has_sampled_visits_on 𝒢 T)
    (C₀ : Set X) (Ω₀ : Set Ω)
    (hC₀ : MeasurableSet C₀) (hΩ₀ : MeasurableSet Ω₀)
    (hPC₀ : (P : Measure X) C₀ = 1) (h𝔓Ω₀ : 𝔓 Ω₀ = 1)
    (hsync : D.pullback_synchronizes_on T C₀ Ω₀ f) :
    is_markovian_graph B f ∧
      𝔓.map f = (P : Measure X) ∧
      ∀ g : Ω → X, D.is_invariant_graph g → Measurable[𝒢.1] g →
        𝔓.map g = (P : Measure X) → g =ᵐ[𝔓] f := by
  classical
  -- One deterministic basin point gives past measurability along a divergent sequence.
  obtain ⟨τ, hτTpos, hτ⟩ := Synchronization.exists_sampling_sequence T hTu
  have hCne : C₀.Nonempty := nonempty_of_measure_ne_zero (by rw [hPC₀]; exact one_ne_zero)
  have hmark := Synchronization.past_measurable_of_synchronization D f hf.1 τ hτ T
    (fun n => (hτTpos n).1) C₀ hCne Ω₀ hΩ₀ h𝔓Ω₀ hsync
  have hfG : Measurable[𝒢.1] f :=
    (show Measurable[B.pastField] f from hmark).mono
      ((B.slab_mono ⊥ ⊤ ⊥ 0 le_rfl le_top).trans hnoise) le_rfl
  -- Independent initialization and bounded convergence identify the marginal law.
  have hlaw := Synchronization.law_of_synchronization D P hP f (hfG.mono 𝒢.2 le_rfl) τ hτ
    (fun n => (hτTpos n).2) T (fun n => (hτTpos n).1)
    C₀ Ω₀ hC₀ hΩ₀ hPC₀ h𝔓Ω₀ hsync
  refine ⟨hmark, hlaw, ?_⟩
  intro g hg hgG hglaw
  -- The support of a compact positive-mass part of the basin has positive relative open sets.
  obtain ⟨K, hKC, hK, hKne, hKpos⟩ :=
    PathLaws.exists_compact_support_in_basin P C₀ hC₀ hPC₀
  have hΩae : Ω₀ ∈ ae 𝔓 := by
    rw [mem_ae_iff, measure_compl hΩ₀ (by finiteness), h𝔓Ω₀]
    simp only [measure_univ, tsub_self]
  -- Intersect the sampled-visit events only over a countable topological basis.
  have hvisitbasis : ∀ᵐ ω ∂𝔓,
      ∀ U ∈ TopologicalSpace.countableBasis X, (K ∩ U).Nonempty →
        ∀ N : ℕ, ∃ t ∈ T, (N : ℝ≥0) ≤ t ∧
          g (B.theta (-(t : ℝ)) ω) ∈ K ∩ U := by
    apply (ae_ball_iff (TopologicalSpace.countable_countableBasis X)).mpr
    intro U hU
    by_cases hne : (K ∩ U).Nonempty
    · have hKU : MeasurableSet (K ∩ U) :=
        hK.measurableSet.inter (TopologicalSpace.isOpen_of_mem_countableBasis hU).measurableSet
      have hA : MeasurableSet[𝒢.1] (g ⁻¹' (K ∩ U)) := hgG hKU
      have hpos : 0 < 𝔓 (g ⁻¹' (K ∩ U)) := by
        rw [← Measure.map_apply hg.1 hKU, hglaw]
        exact hKpos U (TopologicalSpace.isOpen_of_mem_countableBasis hU) hne
      filter_upwards [hvisits (g ⁻¹' (K ∩ U)) hA hpos] with ω hω
      exact fun _ => hω
    · exact ae_of_all _ fun _ h => (hne h).elim
  -- Fixed-time identities and continuity share one event because the sampling set is countable.
  filter_upwards [hΩae, hvisitbasis,
    Synchronization.pullback_graph_and_continuity D g hg T hTc] with ω hω hvisit hgraph
  -- Continuity makes the visited tail unions open; Baire contradicts a nonzero graph distance.
  exact RandomDynamicalSystems.eq_of_dense_tail_visits K hK hKne T
    (fun t x => D.phi t (B.theta (-(t : ℝ)) ω) x)
    (fun t => g (B.theta (-(t : ℝ)) ω)) (g ω) (f ω) hvisit
    (fun t ht => (hgraph t ht).1) (fun t ht => (hgraph t ht).2)
    (fun x hx => hsync x (hKC hx) ω hω)

end KPZErgodicity.AppendixE

end
