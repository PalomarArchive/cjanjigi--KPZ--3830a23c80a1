module

public import KPZErgodicity.AppendixE.PullbackWeakLimit
public import KPZErgodicity.AppendixE.Provider.InvariantIffConditionalCovariance
public import KPZErgodicity.Frozen.AppendixE.IsMarkovian
public import KPZErgodicity.Frozen.AppendixE.CocycleHasPullbackWeakLimit

/-! The pullback limit, conditional covariance and its invariant lift (`def-mu`, `Th-inv`, `skew`). -/

@[expose] public section

namespace KPZErgodicity.AppendixE

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

variable {Ω X : Type*} [mΩ : MeasurableSpace Ω]
variable [MetricSpace X] [CompleteSpace X] [MeasurableSpace X]
variable [BorelSpace X] [PolishSpace X] [Nonempty X]
variable {𝔓 : Measure Ω} [IsProbabilityMeasure 𝔓]
variable {B : WhiteNoiseBase 𝔓}

omit [CompleteSpace X] [PolishSpace X] [Nonempty X] [IsProbabilityMeasure 𝔓] in
private theorem pullback_covariance (D : Cocycle (X := X) B)
    (P : ProbabilityMeasure X) (μ : Ω → ProbabilityMeasure X)
    (hlim : D.has_pullback_weak_limit P μ) :
    D.has_conditional_covariance μ := by
  intro t _ht
  have hn : Tendsto (fun n : ℕ => (n : ℝ≥0)) atTop atTop :=
    tendsto_natCast_atTop_atTop
  have hnt : Tendsto (fun n : ℕ => (n : ℝ≥0) + t) atTop atTop :=
    tendsto_atTop_mono (fun n => le_self_add) hn
  have hshift := (B.measure_preserving (t : ℝ)).quasiMeasurePreserving.ae
    (hlim _ hnt)
  have hco (n : ℕ) :=
    (B.measure_preserving (-(n : ℝ))).quasiMeasurePreserving.ae (D.cocycle n t)
  -- Intersect the countably many cocycle events for the integer pullbacks.
  filter_upwards [hlim _ hn, hshift, D.phi_continuous, ae_all_iff.mpr hco]
    with ω hω hωt hc hcomp
  have hcont : Continuous (D.phi t ω) :=
    hc.comp (continuous_const.prodMk continuous_id)
  have hleft := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hω hcont
  have heq (n : ℕ) :
      D.pushforward t ω (D.pullbackLaw P n ω) =
        D.pushforward ((n : ℝ≥0) + t)
          (B.theta (-(((n : ℝ≥0) + t : ℝ≥0) : ℝ))
            (B.theta (t : ℝ) ω)) P := by
    have hcancel : B.theta (n : ℝ) (B.theta (-(n : ℝ)) ω) = ω := by
      rw [← B.theta_add, add_neg_cancel, B.theta_zero]
    have hbase :
        B.theta (-(((n : ℝ≥0) + t : ℝ≥0) : ℝ)) (B.theta (t : ℝ) ω) =
          B.theta (-(n : ℝ)) ω := by
      rw [← B.theta_add]
      congr 1
      simp only [NNReal.coe_add, NNReal.coe_natCast]
      ring
    have hmeas (s : ℝ≥0) (η : Ω) : Measurable (D.phi s η) :=
      (D.phi_measurable s).comp measurable_prodMk_left
    apply ProbabilityMeasure.toMeasure_injective
    change ((P.map (D.phi n (B.theta (-(n : ℝ)) ω))).map (D.phi t ω) : Measure X) = _
    rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
      Measure.map_map (hmeas t ω) (hmeas n _)]
    rw [Cocycle.pushforward, ProbabilityMeasure.toMeasure_map, hbase]
    congr 1
    funext x
    simpa only [NNReal.coe_natCast, hcancel, Function.comp_def] using ((hcomp n) x).symm
  -- Continuous pushforward and the shifted sequence have the same weak limit.
  have hright : Tendsto
      (fun n : ℕ => D.pushforward t ω
        (D.pullbackLaw P n ω))
      atTop (𝓝 (μ (B.theta (t : ℝ) ω))) := by
    simpa only [heq] using hωt
  exact tendsto_nhds_unique hleft hright

omit [CompleteSpace X] [BorelSpace X] [PolishSpace X] [Nonempty X] in
private theorem pullback_joint_marginal (D : Cocycle (X := X) B)
    (P : ProbabilityMeasure X) (hP : D.is_stationary P) (n : ℕ) :
    (𝔓 ⊗ₘ conditionalKernel
      (fun ω => D.pullbackLaw P n ω)
      ((measurable_pullbackLaw D P n).mono (B.slab_le _ _) le_rfl)).map Prod.snd = (P : Measure X) := by
  let η := fun ω => D.pullbackLaw P n ω
  ext A hA
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  rw [Measure.map_apply measurable_snd hA,
    Measure.compProd_apply (measurable_snd hA)]
  change (∫⁻ ω, (η ω : Measure X) A ∂𝔓).toReal = _
  have heval : Measurable (fun ω => (η ω : Measure X) A) :=
    (Measure.measurable_coe hA).comp
      (measurable_subtype_coe.comp ((measurable_pullbackLaw D P n).mono (B.slab_le _ _) le_rfl))
  rw [← integral_toReal heval.aemeasurable
    (ae_of_all _ fun ω => measure_lt_top (η ω : Measure X) A)]
  exact (pullback_evaluation_mean D P hP n A hA).2

/-- The past pullback limit and its invariant Markovian lift, as in
`def-mu`, `Th-inv`, and `skew`. -/
theorem pullback_limit_and_covariance_provider
    {Ω : Type*} {X : Type*} [mΩ : MeasurableSpace Ω] [MetricSpace X] [CompleteSpace X]
    [MeasurableSpace X] [BorelSpace X] [PolishSpace X] [Nonempty X]
    {𝔓 : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure 𝔓]
    {B : KPZErgodicity.AppendixE.WhiteNoiseBase 𝔓} (D : Cocycle (X := X) B)
    (P : ProbabilityMeasure X) (hP : D.is_stationary P) :
    ∃ μ : Ω → ProbabilityMeasure X,
      Measurable[B.pastField, borel (ProbabilityMeasure X)] μ ∧
      D.has_pullback_weak_limit P μ ∧ D.has_conditional_covariance μ ∧
      ∃ ρ : Measure (Ω × X), is_conditional_law (𝔓 := 𝔓) ρ μ ∧
        D.is_invariant ρ ∧ is_markovian B ρ ∧ ρ.map Prod.snd = (P : Measure X) := by
  -- Use the single past-measurable version supplied by the pullback theorem.
  obtain ⟨μ, hμ, hlim⟩ := pullback_weak_limit D P hP
  have hcov := pullback_covariance D P μ hlim
  have hμambient : Measurable μ := by
    rw [← PathLaws.probabilityMeasure_borel_eq] at hμ
    exact hμ.mono (B.slab_le _ _) le_rfl
  let ρ := 𝔓 ⊗ₘ conditionalKernel μ hμambient
  have hdis : is_conditional_law (𝔓 := 𝔓) ρ μ :=
    is_conditional_law_compProd 𝔓 μ hμambient
  have hbase : ρ.map Prod.fst = 𝔓 := Measure.fst_compProd _ _
  -- Composite product gives the lift, and covariance gives its invariance.
  refine ⟨μ, hμ, hlim, hcov, ρ, hdis,
    (invariant_iff_conditional_covariance_provider D ρ inferInstance hbase μ hdis).mpr hcov,
    ⟨μ, hμ, hdis⟩, ?_⟩
  -- Bounded convergence identifies its state marginal on continuous tests.
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  let : BorelSpace (ProbabilityMeasure X) := ⟨PathLaws.probabilityMeasure_borel_eq⟩
  let η := fun n : ℕ => fun ω => D.pullbackLaw P n ω
  have htest : Measurable (fun ν : ProbabilityMeasure X => ∫ x, f x ∂(ν : Measure X)) :=
    (ProbabilityMeasure.continuous_integral_boundedContinuousFunction f).measurable
  have hmean (n : ℕ) :
      (∫ ω, ∫ x, f x ∂(η n ω : Measure X) ∂𝔓) = ∫ x, f x ∂(P : Measure X) := by
    have hj := pullback_joint_marginal D P hP n
    have hi : Integrable (fun z : Ω × X => f z.2)
        (𝔓 ⊗ₘ conditionalKernel (η n) ((measurable_pullbackLaw D P n).mono (B.slab_le _ _) le_rfl)) :=
      Integrable.of_bound (f.continuous.measurable.comp measurable_snd).aestronglyMeasurable
        ‖f‖ (ae_of_all _ fun z => f.norm_coe_le_norm z.2)
    calc
      _ = ∫ z, f z.2 ∂(𝔓 ⊗ₘ conditionalKernel (η n)
          ((measurable_pullbackLaw D P n).mono (B.slab_le _ _) le_rfl)) := (Measure.integral_compProd hi).symm
      _ = ∫ x, f x ∂(P : Measure X) := by
        rw [← integral_map measurable_snd.aemeasurable
          f.continuous.measurable.aestronglyMeasurable, hj]
  have hconv := tendsto_integral_of_dominated_convergence (fun _ : Ω => ‖f‖)
    (fun n => (htest.comp ((measurable_pullbackLaw D P n).mono (B.slab_le _ _) le_rfl)).aestronglyMeasurable)
    (integrable_const _) (fun n => ae_of_all _ fun ω => f.norm_integral_le_norm _)
    ((hlim (fun n : ℕ => (n : ℝ≥0)) tendsto_natCast_atTop_atTop).mono
      (fun ω hω => (ProbabilityMeasure.continuous_integral_boundedContinuousFunction f).tendsto
        (μ ω) |>.comp hω))
  have hident : (∫ ω, ∫ x, f x ∂(μ ω : Measure X) ∂𝔓) =
      ∫ x, f x ∂(P : Measure X) := by
    have hconst : Tendsto (fun n => ∫ ω, ∫ x, f x ∂(η n ω : Measure X) ∂𝔓)
        atTop (𝓝 (∫ x, f x ∂(P : Measure X))) := by
      simpa only [hmean] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => ∫ x, f x ∂(P : Measure X))
          atTop (𝓝 (∫ x, f x ∂(P : Measure X))))
    exact tendsto_nhds_unique hconv hconst
  rw [integral_map measurable_snd.aemeasurable f.continuous.measurable.aestronglyMeasurable]
  exact (hdis.2 (fun z => f z.2) (f.continuous.measurable.comp measurable_snd)
    ⟨‖f‖, fun z => by simpa only [← Real.norm_eq_abs] using f.norm_coe_le_norm z.2⟩).2.2.2.trans hident

end KPZErgodicity.AppendixE

end
