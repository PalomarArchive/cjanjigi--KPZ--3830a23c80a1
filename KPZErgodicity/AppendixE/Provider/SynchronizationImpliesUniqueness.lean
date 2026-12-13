module

public import KPZErgodicity.AppendixE.Provider.SynchronizationImpliesUniquenessAux
public import PathLaws.Measure.ProbabilityMeasurePolish
public import KPZErgodicity.AppendixE.NoiseMixing
public import KPZErgodicity.AppendixE.Provider.WhiteNoiseBaseHasSampledVisitsOnOfIsMixingOn

@[expose] public section

/-!
# Synchronization and uniqueness for ambient-measurable invariant graphs

The repaired proof of `syn=>uniq`, `sync-aux`, and `fi-inv` conditions the competitor
on the full noise field. The core has the single temporary dependency authorized
for KM-PROVE-SYNUNIQ r2: probability measures on Polish spaces are Polish.
-/

universe u v

namespace KPZErgodicity.AppendixE

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology BoundedContinuousFunction

/-- `syn=>uniq`: synchronization gives a Markovian graph of law `P` and identifies
all ambient-measurable invariant competitors of that law. The only additional
premise is the general Polish-space fact reserved for the separate library task. -/
theorem synchronization_implies_uniqueness_of_deps
    {Ω : Type u} {X : Type v} [mΩ : MeasurableSpace Ω] [MetricSpace X] [CompleteSpace X]
    [MeasurableSpace X] [BorelSpace X] [PolishSpace X] [Nonempty X]
    {𝔓 : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure 𝔓]
    {B : KPZErgodicity.AppendixE.WhiteNoiseBase 𝔓} (D : Cocycle (X := X) B)
    (P : ProbabilityMeasure X) (hP : D.is_stationary P)
    (f : Ω → X) (hf : D.is_invariant_graph f)
    (T : Set ℝ≥0) (hTc : T.Countable) (hTu : ¬ BddAbove T)
    (C₀ : Set X) (Ω₀ : Set Ω)
    (hC₀ : MeasurableSet C₀) (hΩ₀ : MeasurableSet Ω₀)
    (hPC₀ : (P : Measure X) C₀ = 1) (h𝔓Ω₀ : 𝔓 Ω₀ = 1)
    (hsync : D.pullback_synchronizes_on T C₀ Ω₀ f)
    (h_polish : ∀ (Y : Type v) [TopologicalSpace Y] [PolishSpace Y]
      [MeasurableSpace Y] [BorelSpace Y], PolishSpace (ProbabilityMeasure Y)) :
    is_markovian_graph B f ∧
      𝔓.map f = (P : Measure X) ∧
      ∀ g : Ω → X, D.is_invariant_graph g → Measurable g →
        𝔓.map g = (P : Measure X) → g =ᵐ[𝔓] f := by
  classical
  -- Step 1: reuse past measurability and the stationary-law identification.
  obtain ⟨τ, hτTpos, hτ⟩ := Synchronization.exists_sampling_sequence T hTu
  have hCne : C₀.Nonempty := nonempty_of_measure_ne_zero (by rw [hPC₀]; exact one_ne_zero)
  have hmark := Synchronization.past_measurable_of_synchronization D f hf.1 τ hτ T
    (fun n => (hτTpos n).1) C₀ hCne Ω₀ hΩ₀ h𝔓Ω₀ hsync
  have hlaw := Synchronization.law_of_synchronization D P hP f hf.1 τ hτ
    (fun n => (hτTpos n).2) T (fun n => (hτTpos n).1)
    C₀ Ω₀ hC₀ hΩ₀ hPC₀ h𝔓Ω₀ hsync
  refine ⟨hmark, hlaw, ?_⟩
  intro g hg hgm hglaw
  have hfnoise : Measurable[B.noiseField] f :=
    (show Measurable[B.pastField] f from hmark).mono
      (B.slab_mono ⊥ ⊤ ⊥ 0 le_rfl le_top) le_rfl
  -- Step 2: take the regular conditional law of g given the entire noise field.
  obtain ⟨κ, hκ, hdis, hcov⟩ := Synchronization.exists_noise_conditional_kernel D g hg
  let : IsMarkovKernel κ := hκ
  let Q : Ω → ProbabilityMeasure X := fun ω => ⟨κ ω, inferInstance⟩
  have hQnoise : Measurable[B.noiseField] Q := κ.measurable.subtype_mk
  have hQm : Measurable Q := hQnoise.mono (B.slab_le ⊥ ⊤) le_rfl
  have hi : Measurable[mΩ, B.noiseField] (id : Ω → Ω) :=
    measurable_id.mono le_rfl (B.slab_le ⊥ ⊤)
  have hiae :=
    @Measurable.aemeasurable Ω Ω mΩ B.noiseField id 𝔓 hi
  let μ : @Measure Ω B.noiseField := @Measure.map Ω Ω mΩ B.noiseField id 𝔓
  -- The common basin has full conditional probability because it has full g-law mass.
  have hz : (∫⁻ ω, κ ω C₀ᶜ ∂μ) = 0 := by
    calc
      (∫⁻ ω, κ ω C₀ᶜ ∂μ) = (μ ⊗ₘ κ) (univ ×ˢ C₀ᶜ) := by
        rw [Measure.compProd_apply_prod MeasurableSet.univ hC₀.compl, setLIntegral_univ]
      _ = 𝔓 (g ⁻¹' C₀ᶜ) := by
        rw [← hdis, Measure.map_apply (f := fun ω => (ω, g ω))
          (hi.prodMk hg.1) (MeasurableSet.univ.prod hC₀.compl)]
        simp only [mk_preimage_prod, preimage_univ, univ_inter]
      _ = 0 := by
        rw [← Measure.map_apply hg.1 hC₀.compl, hglaw,
          measure_compl hC₀ (by finiteness), hPC₀, measure_univ, tsub_self]
  have hQbasin : ∀ᵐ ω ∂𝔓, (Q ω : Measure X) C₀ = 1 := by
    have hzero := (lintegral_eq_zero_iff (Kernel.measurable_coe κ hC₀.compl)).mp hz
    filter_upwards [ae_of_ae_map (mβ := B.noiseField) hiae hzero] with ω hω
    change κ ω C₀ᶜ = 0 at hω
    have hsum := measure_add_measure_compl (μ := κ ω) hC₀
    change κ ω C₀ = 1
    simpa only [hω, add_zero, measure_univ] using hsum
  -- Step 3: the sole supplied dependency makes the weak probability space Polish.
  have : PolishSpace (ProbabilityMeasure X) := h_polish X
  let : BorelSpace (ProbabilityMeasure X) := ⟨PathLaws.probabilityMeasure_borel_eq⟩
  let := TopologicalSpace.upgradeIsCompletelyMetrizable (ProbabilityMeasure X)
  let L : ProbabilityMeasure (ProbabilityMeasure X) :=
    ⟨𝔓.map Q, inferInstance⟩
  let basin : Set (ProbabilityMeasure X) := {q | (q : Measure X) C₀ = 1}
  have hbasin : MeasurableSet basin :=
    ((Measure.measurable_coe hC₀).comp measurable_subtype_coe) (measurableSet_singleton 1)
  have hLbasin : (L : Measure (ProbabilityMeasure X)) basin = 1 := by
    rw [show (L : Measure (ProbabilityMeasure X)) = 𝔓.map Q from rfl,
      Measure.map_apply hQm hbasin]
    have hzero : 𝔓 (Q ⁻¹' basin)ᶜ = 0 := hQbasin
    have hsum := measure_add_measure_compl (μ := 𝔓) (hQm hbasin)
    simpa only [hzero, add_zero, measure_univ] using hsum
  obtain ⟨K, hKbasin, hK, hKne, hKpos⟩ :=
    PathLaws.exists_compact_support_in_basin L basin hbasin hLbasin
  let 𝒢 : Set.Iic mΩ := ⟨B.noiseField, B.slab_le ⊥ ⊤⟩
  have hvisits : B.has_sampled_visits_on 𝒢 T :=
    B.has_sampled_visits_on_of_is_mixing_on_provider 𝒢 B.noiseField_is_mixing_on T hTc hTu
  -- Noise mixing supplies simultaneous visits to the relative countable basis of K.
  have hvisitbasis : ∀ᵐ ω ∂𝔓,
      ∀ U ∈ TopologicalSpace.countableBasis (ProbabilityMeasure X), (K ∩ U).Nonempty →
        ∀ N : ℕ, ∃ t ∈ T, (N : ℝ≥0) ≤ t ∧
          Q (B.theta (-(t : ℝ)) ω) ∈ K ∩ U := by
    apply (ae_ball_iff (TopologicalSpace.countable_countableBasis (ProbabilityMeasure X))).mpr
    intro U hU
    by_cases hne : (K ∩ U).Nonempty
    · have hKU : MeasurableSet (K ∩ U) :=
        hK.measurableSet.inter (TopologicalSpace.isOpen_of_mem_countableBasis hU).measurableSet
      have hA : MeasurableSet[B.noiseField] (Q ⁻¹' (K ∩ U)) := hQnoise hKU
      have hpos : 0 < 𝔓 (Q ⁻¹' (K ∩ U)) := by
        rw [← Measure.map_apply hQm hKU]
        exact hKpos U (TopologicalSpace.isOpen_of_mem_countableBasis hU) hne
      filter_upwards [hvisits (Q ⁻¹' (K ∩ U)) hA hpos] with ω hω
      exact fun _ => hω
    · exact ae_of_all _ fun _ h => (hne h).elim
  have hcovT : ∀ᵐ ω ∂𝔓, ∀ t ∈ T,
      (Q (B.theta (-(t : ℝ)) ω)).map (D.phi t (B.theta (-(t : ℝ)) ω)) = Q ω := by
    apply (ae_ball_iff hTc).mpr
    intro t _
    by_cases ht : t = 0
    · subst t
      exact ae_of_all _ fun ω => by
        apply ProbabilityMeasure.toMeasure_injective
        simp only [NNReal.coe_zero, neg_zero, B.theta_zero, ProbabilityMeasure.toMeasure_map]
        have hzero : D.phi 0 ω = id := funext (D.phi_zero ω)
        rw [hzero, Measure.map_id]
    · filter_upwards [hcov t (pos_iff_ne_zero.mpr ht)] with ω hω
      exact ProbabilityMeasure.toMeasure_injective hω.symm
  have hΩae : Ω₀ ∈ ae 𝔓 := by
    rw [mem_ae_iff, measure_compl hΩ₀ (by finiteness), h𝔓Ω₀]
    simp only [measure_univ, tsub_self]
  -- Step 4: apply the deterministic Baire theorem to the continuous integral tests on K.
  have hdirac : ∀ᵐ ω ∂𝔓,
      Q ω = (⟨Measure.dirac (f ω), inferInstance⟩ : ProbabilityMeasure X) := by
    filter_upwards [hΩae, hvisitbasis, hcovT,
      Synchronization.pullback_graph_and_continuity D g hg T hTc]
      with ω hω hvisit hgraph hcont
    let h : X →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
      (fun x => min 1 (dist x (f ω)))
      (continuous_const.min (continuous_id.dist continuous_const)) 1 (fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_min zero_le_one dist_nonneg)]
        exact min_le_left _ _)
    let H : ℝ≥0 → ProbabilityMeasure X → ℝ := fun t q =>
      ∫ x, h (D.phi t (B.theta (-(t : ℝ)) ω) x) ∂(q : Measure X)
    let c : ℝ := ∫ x, h x ∂(Q ω : Measure X)
    have hψm (t : ℝ≥0) : Measurable (D.phi t (B.theta (-(t : ℝ)) ω)) :=
      (Synchronization.pullback_measurable D t).comp measurable_prodMk_left
    -- Bounded continuous integrands make each H_t continuous in the weak topology.
    have hHcont (t : ℝ≥0) (ht : t ∈ T) : Continuous (H t) :=
      ProbabilityMeasure.continuous_integral_boundedContinuousFunction
        (h.compContinuous ⟨D.phi t (B.theta (-(t : ℝ)) ω), (hcont t ht).2⟩)
    -- Covariance makes the value at every visited conditional probability equal c.
    have hHconst (t : ℝ≥0) (ht : t ∈ T) :
        H t (Q (B.theta (-(t : ℝ)) ω)) = c := by
      change (∫ x, h (D.phi t (B.theta (-(t : ℝ)) ω) x)
        ∂(Q (B.theta (-(t : ℝ)) ω) : Measure X)) = c
      rw [← integral_map (hψm t).aemeasurable h.continuous.measurable.aestronglyMeasurable]
      change (∫ x, h x ∂((Q (B.theta (-(t : ℝ)) ω)).map
        (D.phi t (B.theta (-(t : ℝ)) ω)) : Measure X)) = c
      rw [hgraph t ht]
    -- For every fixed q in K, bounded convergence gives H_t(q) tending to zero.
    have hHlim (q : ProbabilityMeasure X) (hq : q ∈ K) :
        Tendsto (fun t => H t q) (atTop ⊓ 𝓟 T) (𝓝 0) := by
      have htendsto := Synchronization.maps_tendsto_dirac_of_synchronization T
        (fun t x => D.phi t (B.theta (-(t : ℝ)) ω) x) hψm
        q C₀ hC₀ (hKbasin hq) (f ω) (fun x hx => hsync x hx ω hω)
      have htest := (ProbabilityMeasure.continuous_integral_boundedContinuousFunction h).continuousAt.tendsto.comp
        htendsto
      change Tendsto (fun t => ∫ x, h x ∂((q : Measure X).map
        (D.phi t (B.theta (-(t : ℝ)) ω)))) (atTop ⊓ 𝓟 T)
        (𝓝 (∫ x, h x ∂Measure.dirac (f ω))) at htest
      simp_rw [integral_map (hψm _).aemeasurable
        h.continuous.measurable.aestronglyMeasurable] at htest
      rw [integral_dirac] at htest
      have hhb : h (f ω) = 0 := by
        change min 1 (dist (f ω) (f ω)) = 0
        rw [dist_self, min_eq_right zero_le_one]
      rw [hhb] at htest
      exact htest
    have hc : c = 0 := Synchronization.zero_of_dense_tail_scalar_tests K hK hKne T H
      (fun t => Q (B.theta (-(t : ℝ)) ω)) c hvisit hHconst hHcont hHlim
    -- The nonnegative truncated distance has zero mean exactly at the Dirac law.
    have hnonneg (x : X) : 0 ≤ h x := le_min zero_le_one dist_nonneg
    have hzero : ∀ᵐ x ∂(Q ω : Measure X), h x = 0 :=
      (integral_eq_zero_iff_of_nonneg hnonneg (h.integrable _)).mp hc
    have hae : (fun x : X => x) =ᵐ[(Q ω : Measure X)] (fun _ => f ω) := by
      filter_upwards [hzero] with x hx
      by_contra hne
      have hpos : 0 < min 1 (dist x (f ω)) := lt_min zero_lt_one (dist_pos.mpr hne)
      exact hpos.ne' hx
    apply ProbabilityMeasure.toMeasure_injective
    have hmap := Measure.map_congr (mβ := inferInstance) hae
    change (Q ω : Measure X).map id = (Q ω : Measure X).map (fun _ => f ω) at hmap
    rw [Measure.map_id, Measure.map_const, measure_univ, one_smul] at hmap
    exact hmap
  -- A Dirac conditional law on the noise-measurable f identifies the ambient g.
  have hδ : Measurable[B.noiseField]
      (fun ω => (⟨Measure.dirac (f ω), inferInstance⟩ : ProbabilityMeasure X)) :=
    (Measure.measurable_dirac.comp hfnoise).subtype_mk
  have hdiracμ := (ae_map_iff hiae (measurableSet_eq_fun hQnoise hδ)).mpr hdirac
  apply Synchronization.graph_eq_of_noise_conditional_dirac g f hgm hfnoise κ hdis
  filter_upwards [hdiracμ] with ω hω
  exact congrArg ProbabilityMeasure.toMeasure hω

/-- `syn=>uniq`: synchronization gives a Markovian graph of law `P` and identifies
all ambient-measurable invariant competitors of that law. -/
theorem synchronization_implies_uniqueness_provider
    {Ω : Type*} {X : Type*} [mΩ : MeasurableSpace Ω] [MetricSpace X] [CompleteSpace X]
    [MeasurableSpace X] [BorelSpace X] [PolishSpace X] [Nonempty X]
    {𝔓 : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure 𝔓]
    {B : KPZErgodicity.AppendixE.WhiteNoiseBase 𝔓} (D : Cocycle (X := X) B)
    (P : ProbabilityMeasure X) (hP : D.is_stationary P)
    (f : Ω → X) (hf : D.is_invariant_graph f)
    (T : Set ℝ≥0) (hTc : T.Countable) (hTu : ¬ BddAbove T)
    (C₀ : Set X) (Ω₀ : Set Ω)
    (hC₀ : MeasurableSet C₀) (hΩ₀ : MeasurableSet Ω₀)
    (hPC₀ : (P : Measure X) C₀ = 1) (h𝔓Ω₀ : 𝔓 Ω₀ = 1)
    (hsync : D.pullback_synchronizes_on T C₀ Ω₀ f) :
    is_markovian_graph B f ∧
      𝔓.map f = (P : Measure X) ∧
      ∀ g : Ω → X, D.is_invariant_graph g → Measurable g →
        𝔓.map g = (P : Measure X) → g =ᵐ[𝔓] f := by
  exact synchronization_implies_uniqueness_of_deps D P hP f hf T hTc hTu C₀ Ω₀
    hC₀ hΩ₀ hPC₀ h𝔓Ω₀ hsync (fun _ => PathLaws.instPolishSpaceProbabilityMeasure)

end KPZErgodicity.AppendixE

end
