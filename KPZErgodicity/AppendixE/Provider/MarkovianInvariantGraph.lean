module

public import KPZErgodicity.Frozen.AppendixE.CocycleIsInvariantGraph
public import KPZErgodicity.Frozen.AppendixE.IsMarkovianGraph
public import KPZErgodicity.Frozen.AppendixE.IsMarkovian
public import KPZErgodicity.Frozen.AppendixE.GraphLaw
public import KPZErgodicity.AppendixE.ConditionalLaws
public import PathLaws.Measure.IndependentKernel
public import KPZErgodicity.Frozen.AppendixE.CocycleIsTotallyErgodic
public import KPZErgodicity.AppendixE.Provider.InvariantGraphLaw
public import PathLaws.Measure.ProbabilityWeakBorel
public import KPZErgodicity.AppendixE.Provider.InvariantGraphEqOfGraphLawEq
public import KPZErgodicity.AppendixE.Provider.MarkovianLiftExistsUnique
public import KPZErgodicity.AppendixE.Provider.StationaryOfMarkovianInvariant
public import KPZErgodicity.Frozen.AppendixE.CocycleIsInvariant
public import KPZErgodicity.AppendixE.GraphLaws

/-! Stationarity, uniqueness and total ergodicity of Markovian invariant graphs (`lm:attr2.iii`). -/

@[expose] public section

namespace KPZErgodicity.AppendixE

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

/-- The graph's conditional law is the Dirac mass at its value (`lm:attr2.iii`). -/
theorem graphLaw_is_markovian
    {Ω X : Type*} [mΩ : MeasurableSpace Ω] [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] [PolishSpace X]
    {𝔓 : Measure Ω} [IsProbabilityMeasure 𝔓]
    {B : WhiteNoiseBase 𝔓} (f : Ω → X) (hf : Measurable f)
    (hM : is_markovian_graph B f) :
    is_markovian B (graphLaw 𝔓 f hf) := by
  refine ⟨(fun ω => ⟨Measure.dirac (f ω), inferInstance⟩), ?_,
    is_conditional_law_graphLaw 𝔓 f hf⟩
  rw [← PathLaws.probabilityMeasure_borel_eq]
  exact (Measure.measurable_dirac.comp hM).subtype_mk

/-- The zero-exit calculation and equal masses give total ergodicity (`lm:attr2.iii`). -/
theorem markovian_graph_totally_ergodic
    {Ω X : Type*} [mΩ : MeasurableSpace Ω] [MetricSpace X] [CompleteSpace X]
    [MeasurableSpace X] [BorelSpace X] [PolishSpace X] [Nonempty X]
    {𝔓 : Measure Ω} [IsProbabilityMeasure 𝔓]
    {B : WhiteNoiseBase 𝔓} (D : Cocycle (X := X) B)
    (f : Ω → X) (hf : D.is_invariant_graph f) (hM : is_markovian_graph B f)
    (P : ProbabilityMeasure X) (hP : 𝔓.map f = (P : Measure X))
    (hstat : D.is_stationary P) : D.is_totally_ergodic P := by
  classical
  refine ⟨hstat, ?_⟩
  intro t ht A hA hAt
  let a : X → ℝ := A.indicator (fun _ => 1)
  have ha : Measurable a := measurable_const.indicator hA
  have ha01 (x : X) : 0 ≤ a x ∧ a x ≤ 1 := by
    by_cases hx : x ∈ A <;> simp [a, hx]
  let H : Ω × X → ℝ := fun z => a z.2 * (1 - a (D.phi t z.1 z.2))
  have hH : Measurable[(B.slab 0 (t : ℝ)).prod inferInstance] H :=
    (ha.comp measurable_snd).mul (measurable_const.sub (ha.comp (D.phi_measurable t)))
  have hphi : Measurable (fun z : Ω × X => D.phi t z.1 z.2) :=
    (D.phi_measurable t).mono
      (sup_le_sup (MeasurableSpace.comap_mono (B.slab_le _ _)) le_rfl) le_rfl
  have hHm : Measurable H := hH.mono
    (sup_le_sup (MeasurableSpace.comap_mono (B.slab_le _ _)) le_rfl) le_rfl
  have hH01 (z : Ω × X) : 0 ≤ H z ∧ H z ≤ 1 := by
    dsimp [H]
    constructor
    · exact mul_nonneg (ha01 _).1 (sub_nonneg.mpr (ha01 _).2)
    · exact (mul_le_mul (ha01 _).2 (show 1 - a (D.phi t z.1 z.2) ≤ 1 by
        linarith only [(ha01 (D.phi t z.1 z.2)).1])
        (sub_nonneg.mpr (ha01 _).2) zero_le_one).trans_eq (one_mul _)
  have hi : Integrable H (𝔓.prod (P : Measure X)) :=
    Integrable.of_bound hHm.aestronglyMeasurable 1
      (ae_of_all _ fun z => by rw [Real.norm_eq_abs, abs_of_nonneg (hH01 z).1]; exact (hH01 z).2)
  let μ : Ω → ProbabilityMeasure X := fun ω => ⟨Measure.dirac (f ω), inferInstance⟩
  have hμ : Measurable μ := (Measure.measurable_dirac.comp hf.1).subtype_mk
  let K := conditionalKernel μ hμ
  have hK (s : Set X) (hs : MeasurableSet s) :
      Measurable[B.pastField] (fun ω => K ω s) := by
    exact (Measure.measurable_coe hs).comp (Measure.measurable_dirac.comp hM)
  let : IsProbabilityMeasure (graphLaw 𝔓 f hf.1) := (invariant_graph_law_provider D f hf).1.1
  have hmean := conditional_kernel_mean μ (is_conditional_law_graphLaw 𝔓 f hf.1) P
    ((graphLaw_state_marginal 𝔓 f hf.1).trans hP)
  -- Past–future independence replaces the past Dirac kernel by its marginal.
  have hind := PathLaws.integral_independent_kernel 𝔓 B.pastField (B.slab 0 (t : ℝ))
    (B.slab_le _ _) (B.slab_le _ _)
    (indep_of_indep_of_le_right (B.independent 0)
      (B.slab_mono 0 ⊤ 0 (t : ℝ) le_rfl le_top))
    K hK P hmean H hH ⟨1, fun z => by
      rw [abs_of_nonneg (hH01 z).1]; exact (hH01 z).2⟩
  -- The invariant-set criterion makes the mean exit probability zero.
  have hzero : (∫ ω, H (ω, f ω) ∂𝔓) = 0 := by
    have hinner : ∀ᵐ x ∂(P : Measure X), (∫ ω, H (ω, x) ∂𝔓) = 0 := by
      filter_upwards [hAt] with x hx
      have he : (∫ ω, a (D.phi t ω x) ∂𝔓) = a x := by
        have hm := (D.phi_measurable t).mono
          (sup_le_sup (MeasurableSpace.comap_mono (B.slab_le _ _)) le_rfl) le_rfl
        have heq := integral_map (hm.comp (measurable_prodMk_right (y := x))).aemeasurable
          ha.aestronglyMeasurable (μ := 𝔓)
        have hxreal := congrArg ENNReal.toReal hx
        change (D.transitionLaw t x : Measure X).real A = _ at hxreal
        change (∫ y, a y ∂(D.transitionLaw t x : Measure X)) =
          (∫ ω, a (D.phi t ω x) ∂𝔓) at heq
        rw [← heq]
        change (∫ y, A.indicator (fun _ => (1 : ℝ)) y
          ∂(D.transitionLaw t x : Measure X)) = a x
        rw [integral_indicator_const (1 : ℝ) hA]
        by_cases hxA : x ∈ A <;> simpa [a, hxA, measureReal_def] using hxreal
      have hiA : Integrable (fun ω => a (D.phi t ω x)) 𝔓 :=
        Integrable.of_bound (ha.comp (hphi.comp measurable_prodMk_right)).aestronglyMeasurable 1
          (ae_of_all _ fun ω => by simpa [abs_of_nonneg (ha01 _).1] using (ha01 (D.phi t ω x)).2)
      change (∫ ω, a x * (1 - a (D.phi t ω x)) ∂𝔓) = 0
      rw [integral_const_mul, integral_sub (integrable_const _) hiA, integral_const,
        probReal_univ, one_smul, he]
      by_cases hxA : x ∈ A <;> simp [a, hxA]
    calc
      _ = ∫ ω, ∫ x, H (ω, x) ∂K ω ∂𝔓 := by
        apply integral_congr_ae
        exact ae_of_all _ fun ω => by
          change H (ω, f ω) = ∫ x, H (ω, x) ∂Measure.dirac (f ω)
          exact (integral_dirac (fun x => H (ω, x)) (f ω)).symm
      _ = ∫ ω, ∫ x, H (ω, x) ∂(P : Measure X) ∂𝔓 := hind.2.2.2
      _ = ∫ x, ∫ ω, H (ω, x) ∂𝔓 ∂(P : Measure X) := integral_integral_swap hi
      _ = 0 := integral_eq_zero_of_ae hinner
  have hnoexit := (integral_eq_zero_iff_of_nonneg
    (fun ω => (hH01 (ω, f ω)).1)
    (Integrable.of_bound (hHm.comp (measurable_id.prodMk hf.1)).aestronglyMeasurable 1
      (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hH01 (ω, f ω)).1]
        exact (hH01 (ω, f ω)).2))).mp hzero
  -- The one-sided inclusion has equal masses because the base preserves its law.
  have hle : (fun ω => a (f ω)) ≤ᵐ[𝔓] (fun ω => a (f (B.theta (t : ℝ) ω))) := by
    filter_upwards [hnoexit, hf.2 t ht] with ω hz hg
    change a (f ω) * (1 - a (D.phi t ω (f ω))) = 0 at hz
    rw [hg] at hz
    by_cases hfa : f ω ∈ A <;> by_cases hft : f (B.theta (t : ℝ) ω) ∈ A <;>
      simp_all [a]
  have hia : Integrable (fun ω => a (f ω)) 𝔓 :=
    Integrable.of_bound (ha.comp hf.1).aestronglyMeasurable 1
      (ae_of_all _ fun ω => by simpa [abs_of_nonneg (ha01 _).1] using (ha01 (f ω)).2)
  have hpres := B.measure_preserving (t : ℝ)
  have hie := hpres.integrable_comp hia.aestronglyMeasurable |>.mpr hia
  have hequal := (integral_eq_iff_of_ae_le hia hie hle).mp
    (by
      have he := integral_map hpres.measurable.aemeasurable
        (hpres.map_eq.symm ▸ hia.aestronglyMeasurable)
      rw [hpres.map_eq] at he
      exact he)
  have hset : D.skewProduct t ⁻¹' (Prod.snd ⁻¹' A) =ᵐ[graphLaw 𝔓 f hf.1] Prod.snd ⁻¹' A := by
    apply (ae_map_iff (measurable_id.prodMk hf.1).aemeasurable
      (show MeasurableSet {z : Ω × X | (z ∈ D.skewProduct t ⁻¹' (Prod.snd ⁻¹' A)) =
        (z ∈ Prod.snd ⁻¹' A)} from ?_)).mpr
    · filter_upwards [hequal, hf.2 t ht] with ω he hg
      change (D.phi t ω (f ω) ∈ A) = (f ω ∈ A)
      rw [hg]
      by_cases hfa : f ω ∈ A <;> by_cases hft : f (B.theta (t : ℝ) ω) ∈ A <;>
        simp_all [a]
    · have hs : Measurable (D.skewProduct t) :=
        ((B.measure_preserving _).measurable.comp measurable_fst).prodMk
          ((D.phi_measurable t).mono
            (sup_le_sup (MeasurableSpace.comap_mono (B.slab_le _ _)) le_rfl) le_rfl)
      simpa only [Set.mem_ofPred_eq, Set.mem_preimage, propext_iff] using (hs (measurable_snd hA)).iff (measurable_snd hA)
  have hfn : Measurable[B.noiseField] f := hM.mono
    (B.slab_mono ⊥ ⊤ ⊥ 0 le_rfl le_top) le_rfl
  have hz := (invariant_graph_law_provider D f hf).2.1 hfn t ht
    (Prod.snd ⁻¹' A) (measurable_snd hA) hset
  have hmarg := congrArg (fun ν : Measure X => ν A)
    ((graphLaw_state_marginal 𝔓 f hf.1).trans hP)
  rw [Measure.map_apply measurable_snd hA] at hmarg
  rw [← hmarg]
  exact hz

/-- `lm:attr2.iii`: a Markovian invariant graph has a stationary, totally ergodic state law
and is unique among Markovian invariant graphs with that law. -/
theorem markovian_invariant_graph_provider
    {Ω : Type*} {X : Type*} [mΩ : MeasurableSpace Ω] [MetricSpace X] [CompleteSpace X]
    [MeasurableSpace X] [BorelSpace X] [PolishSpace X] [Nonempty X]
    {𝔓 : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure 𝔓]
    {B : KPZErgodicity.AppendixE.WhiteNoiseBase 𝔓} (D : Cocycle (X := X) B)
    (f : Ω → X) (hf : D.is_invariant_graph f)
    (hM : is_markovian_graph B f) (P : ProbabilityMeasure X)
    (hP : 𝔓.map f = (P : Measure X)) :
    D.is_stationary P ∧ D.is_totally_ergodic P ∧
      ∀ g : Ω → X, D.is_invariant_graph g → is_markovian_graph B g →
        𝔓.map g = (P : Measure X) → f =ᵐ[𝔓] g := by
  -- The Dirac past kernel makes the invariant graph law a Markovian lift.
  have hInv := (invariant_graph_law_provider D f hf).1
  have hMark := graphLaw_is_markovian f hf.1 hM
  have hMarg := (graphLaw_state_marginal 𝔓 f hf.1).trans hP
  have hlift : IsMarkovianInvariantLift D P (graphLaw 𝔓 f hf.1) := ⟨hInv, hMark, hMarg⟩
  have hstat := stationary_of_markovian_invariant_provider D _ hlift.1 hlift.2.1 P hlift.2.2
  have huniqGraph : ∀ g : Ω → X, D.is_invariant_graph g → is_markovian_graph B g →
      𝔓.map g = (P : Measure X) → f =ᵐ[𝔓] g := by
    intro g hg hMg hPg
    -- Uniqueness of the Markovian lift identifies the two graph laws.
    obtain ⟨ρ, _, huniq⟩ := markovian_lift_exists_unique_provider D P hstat
    have hfg : graphLaw 𝔓 g hg.1 = graphLaw 𝔓 f hf.1 :=
      (huniq _ ⟨(invariant_graph_law_provider D g hg).1,
        graphLaw_is_markovian g hg.1 hMg,
        (graphLaw_state_marginal 𝔓 g hg.1).trans hPg⟩).trans
        (huniq _ hlift).symm
    -- Equality of graph laws identifies the graph values almost surely.
    exact invariant_graph_eq_of_graphLaw_eq_provider D f g hf hg hfg

  -- Zero exit and equal masses give total ergodicity; assemble the conclusions.
  have htot := markovian_graph_totally_ergodic D f hf hM P hP hstat
  exact ⟨hstat, htot, huniqGraph⟩

end KPZErgodicity.AppendixE

end
