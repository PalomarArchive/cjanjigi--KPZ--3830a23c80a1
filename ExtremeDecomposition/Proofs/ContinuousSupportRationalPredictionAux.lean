module

public import ExtremeDecomposition.Proofs.ContinuousRationalEmbedding
public import ExtremeDecomposition.Provider.RealTime.RealTimeMarkov.RationalSkeletonMeasurable
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Probability.CondVar

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology ProbabilityTheory

namespace ExtremeDecomposition

/-- The mean-square prediction error is the difference of the squared norms of
the observation and its conditional prediction. This is the orthogonal-projection
identity used in the Q2 consequence of Dynkin §9.2. -/
theorem integral_squared_prediction_error {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (m : MeasurableSpace Ω) (hm : m ≤ mΩ)
    (f : Ω → ℝ) (hf : MemLp f 2 μ) :
    Integrable (fun ω => (f ω - μ[f | m] ω) ^ 2) μ ∧
      Integrable (fun ω => f ω ^ 2) μ ∧
      Integrable (fun ω => μ[f | m] ω ^ 2) μ ∧
      (∫ ω, (f ω - μ[f | m] ω) ^ 2 ∂μ) =
        (∫ ω, f ω ^ 2 ∂μ) - ∫ ω, μ[f | m] ω ^ 2 ∂μ := by
  have hpred : MemLp (μ[f | m]) 2 μ := hf.condExp one_le_two
  have hres : Integrable (fun ω => (f ω - μ[f | m] ω) ^ 2) μ :=
    (hf.sub hpred).integrable_sq
  refine ⟨hres, hf.integrable_sq, hpred.integrable_sq, ?_⟩
  -- Integrate the conditional-variance identity and remove conditional expectations.
  calc
    _ = ∫ ω, Var[f; μ | m] ω ∂μ := (integral_condExp hm).symm
    _ = ∫ ω, (μ[f ^ 2 | m] ω - μ[f | m] ω ^ 2) ∂μ :=
      integral_congr_ae (condVar_ae_eq_condExp_sq_sub_sq_condExp hm hf)
    _ = (∫ ω, μ[f ^ 2 | m] ω ∂μ) - ∫ ω, μ[f | m] ω ^ 2 ∂μ :=
      integral_sub integrable_condExp hpred.integrable_sq
    _ = _ := by rw [integral_condExp hm]; rfl

/-- Enlarging the conditioning field decreases mean-square prediction error.
This is the Jensen and tower step of the Q2 argument following Dynkin §9.2. -/
theorem integral_squared_prediction_error_antitone {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (m₁ m₂ : MeasurableSpace Ω)
    (hm₁₂ : m₁ ≤ m₂) (hm₂ : m₂ ≤ mΩ) (f : Ω → ℝ) (hf : MemLp f 2 μ) :
    Integrable (fun ω => (f ω - μ[f | m₂] ω) ^ 2) μ ∧
      Integrable (fun ω => (f ω - μ[f | m₁] ω) ^ 2) μ ∧
      (∫ ω, (f ω - μ[f | m₂] ω) ^ 2 ∂μ) ≤
        ∫ ω, (f ω - μ[f | m₁] ω) ^ 2 ∂μ := by
  have h₂ := integral_squared_prediction_error (mΩ := mΩ) μ m₂ hm₂ f hf
  have h₁ := integral_squared_prediction_error (mΩ := mΩ) μ m₁ (hm₁₂.trans hm₂) f hf
  refine ⟨h₂.1, h₁.1, ?_⟩
  have hpred : MemLp (μ[f | m₂]) 2 μ := hf.condExp one_le_two
  -- Jensen contracts the earlier conditional prediction of the later one.
  have hJ := integral_norm_condExp_rpow_le (μ := μ) (m := m₁)
    (f := μ[f | m₂]) (p := (2 : ℝ)) (by norm_num) (by
      simpa only [Real.rpow_two, Real.norm_eq_abs, sq_abs] using hpred.integrable_sq)
  have htower := condExp_condExp_of_le hm₁₂ hm₂ (μ := μ) (f := f)
  have hnorm : (∫ ω, μ[f | m₁] ω ^ 2 ∂μ) ≤ ∫ ω, μ[f | m₂] ω ^ 2 ∂μ := by
    have heq : (fun ω => ‖μ[μ[f | m₂] | m₁] ω‖ ^ (2 : ℝ)) =ᵐ[μ]
        (fun ω => μ[f | m₁] ω ^ 2) := by
      filter_upwards [htower] with ω hω
      simp only [hω, Real.rpow_two, Real.norm_eq_abs, sq_abs]
    rw [integral_congr_ae heq] at hJ
    simpa only [Real.rpow_two, Real.norm_eq_abs, sq_abs] using hJ
  -- Subtract the squared prediction norms from the same observation norm.
  rw [h₂.2.2.2, h₁.2.2.2]
  exact sub_le_sub_left hnorm _

/-- Conditional prediction has no larger mean-square error than a measurable
test of the conditioning field. This is the comparison with the earlier
observation in the Q2 argument following Dynkin §9.2. -/
theorem integral_squared_prediction_error_le {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (m : MeasurableSpace Ω) (hm : m ≤ mΩ)
    (f g : Ω → ℝ) (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (hgmeas : StronglyMeasurable[m] g) :
    Integrable (fun ω => (f ω - μ[f | m] ω) ^ 2) μ ∧
      Integrable (fun ω => (f ω - g ω) ^ 2) μ ∧
      (∫ ω, (f ω - μ[f | m] ω) ^ 2 ∂μ) ≤ ∫ ω, (f ω - g ω) ^ 2 ∂μ := by
  have herror := integral_squared_prediction_error (mΩ := mΩ) μ m hm f hf
  have hdiff := integral_squared_prediction_error (mΩ := mΩ) μ m hm (f - g) (hf.sub hg)
  refine ⟨herror.1, (hf.sub hg).integrable_sq, ?_⟩
  -- Subtracting a measurable predictor leaves the conditional residual unchanged.
  have hcond : μ[f - g | m] =ᵐ[μ] (μ[f | m] - g) := by
    have hsub := condExp_sub (hf.integrable one_le_two) (hg.integrable one_le_two) m
    rw [condExp_of_stronglyMeasurable hm hgmeas (hg.integrable one_le_two)] at hsub
    exact hsub
  have hres : (fun ω => ((f - g) ω - μ[f - g | m] ω) ^ 2) =ᵐ[μ]
      (fun ω => (f ω - μ[f | m] ω) ^ 2) := by
    filter_upwards [hcond] with ω hω
    simp only [hω, Pi.sub_apply, sub_sub_sub_cancel_right]
  -- The prediction-error identity discards a nonnegative squared norm.
  calc
    _ = ∫ ω, ((f - g) ω - μ[f - g | m] ω) ^ 2 ∂μ :=
      (integral_congr_ae hres).symm
    _ = (∫ ω, (f - g) ω ^ 2 ∂μ) - ∫ ω, μ[f - g | m] ω ^ 2 ∂μ := hdiff.2.2.2
    _ ≤ _ := sub_le_self _ (integral_nonneg fun _ => sq_nonneg _)

/-- Under the rational support condition in the Q2 consequence of Dynkin §9.2,
almost every raw path has a rational skeleton extending to a continuous path. -/
theorem realTime_ae_rationalSkeleton_mem_continuous_range {E : Type*}
    [TopologicalSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
    (P : ProbabilityMeasure (ProcessPath (fun _ : ℝ => E)))
    (hD : (P.map rationalSkeleton : Measure (ProcessPath (fun _ : ℚ => E)))
      (range (continuousPathSkeleton (E := E))) = 1) :
    ∀ᵐ ω ∂(P : Measure _), rationalSkeleton ω ∈
      range (continuousPathSkeleton (E := E)) := by
  -- The Borel embedding makes the support condition an almost-sure statement.
  have hB := (continuousPathSkeleton_measurableEmbedding (E := E)).measurableSet_range
  have hfull : ∀ᵐ z ∂(P.map rationalSkeleton : Measure _),
      z ∈ range (continuousPathSkeleton (E := E)) :=
    (mem_ae_iff_prob_eq_one hB).mpr hD
  -- Pull this full event back from the rational marginal.
  rw [ProbabilityMeasure.toMeasure_map] at hfull
  exact ae_of_ae_map rationalSkeleton_measurable_provider.aemeasurable hfull

/-- Bounded observations have integrable squared increments at any two times.
This supplies the integrability guards for the Q2 prediction argument following
Dynkin §9.2. -/
theorem realTime_integrable_squared_increment {E : Type*} [TopologicalSpace E]
    [MeasurableSpace E] [BorelSpace E]
    (P : ProbabilityMeasure (ProcessPath (fun _ : ℝ => E)))
    (b : BoundedContinuousFunction E ℝ) (s t : ℝ) :
    Integrable (fun ω : ProcessPath (fun _ : ℝ => E) => (b (ω t) - b (ω s)) ^ 2)
      (P : Measure _) := by
  -- Both observations are measurable and their difference is uniformly bounded.
  have hmeas : Measurable (fun ω : ProcessPath (fun _ : ℝ => E) =>
      (b (ω t) - b (ω s)) ^ 2) :=
    ((b.continuous.measurable.comp (measurable_pi_apply t)).sub
      (b.continuous.measurable.comp (measurable_pi_apply s))).pow_const 2
  have hbound (ω : ProcessPath (fun _ : ℝ => E)) :
      ‖(b (ω t) - b (ω s)) ^ 2‖ ≤ (2 * ‖b‖) ^ 2 := by
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _)
      (by simpa only [dist_eq_norm] using b.dist_le_two_norm (ω t) (ω s)) 2
  exact (integrable_const ((2 * ‖b‖) ^ 2)).mono' hmeas.aestronglyMeasurable
    (ae_of_all _ hbound)

/-- Continuous rational support makes rational increments tend to zero in mean
square. This is the rational-gap step in the Q2 prediction argument following
Dynkin §9.2; it requires no continuity assumption on the transition semigroup. -/
theorem realTime_rational_squared_increment_tendsto_zero {E : Type*}
    [TopologicalSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
    (P : ProbabilityMeasure (ProcessPath (fun _ : ℝ => E)))
    (hD : (P.map rationalSkeleton : Measure (ProcessPath (fun _ : ℚ => E)))
      (range (continuousPathSkeleton (E := E))) = 1)
    (b : BoundedContinuousFunction E ℝ) (q : ℚ) (u : ℕ → ℚ)
    (hu : Tendsto (fun n => (u n : ℝ)) atTop (𝓝 (q : ℝ))) :
    (∀ n, Integrable (fun ω : ProcessPath (fun _ : ℝ => E) =>
      (b (ω (u n : ℝ)) - b (ω (q : ℝ))) ^ 2)
      (P : Measure _)) ∧
    Tendsto (fun n => ∫ ω : ProcessPath (fun _ : ℝ => E),
      (b (ω (u n : ℝ)) - b (ω (q : ℝ))) ^ 2
      ∂(P : Measure _)) atTop (𝓝 0) := by
  refine ⟨fun n => realTime_integrable_squared_increment P b _ _, ?_⟩
  -- Continuity of a reconstructed path gives pointwise convergence on the full support.
  have hlim : ∀ᵐ ω ∂(P : Measure (ProcessPath (fun _ : ℝ => E))), Tendsto
      (fun n => (b (ω (u n : ℝ)) - b (ω (q : ℝ))) ^ 2) atTop (𝓝 0) := by
    filter_upwards [realTime_ae_rationalSkeleton_mem_continuous_range P hD] with ω hω
    obtain ⟨f, hf⟩ := hω
    have heq (r : ℚ) : f (r : ℝ) = ω (r : ℝ) := congrFun hf r
    have hobs : Tendsto (fun n => b (f (u n : ℝ))) atTop (𝓝 (b (f (q : ℝ)))) :=
      (b.continuous.comp f.continuous).continuousAt.tendsto.comp hu
    simpa only [Function.comp_def, heq, sub_self, zero_pow (by decide : 2 ≠ 0)] using
      (hobs.sub_const (b (f (q : ℝ)))).pow 2
  -- The fixed bound for squared increments permits dominated convergence.
  have hbound (n : ℕ) (ω : ProcessPath (fun _ : ℝ => E)) :
      ‖(b (ω (u n : ℝ)) - b (ω (q : ℝ))) ^ 2‖ ≤ (2 * ‖b‖) ^ 2 := by
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _)
      (by simpa only [dist_eq_norm] using b.dist_le_two_norm (ω (u n : ℝ)) (ω (q : ℝ))) 2
  have hdc := tendsto_integral_of_dominated_convergence
    (μ := (P : Measure _)) (f := fun _ => (0 : ℝ))
    (fun _ => (2 * ‖b‖) ^ 2)
    (fun n => (realTime_integrable_squared_increment P b (q : ℝ) (u n : ℝ)).1)
    (integrable_const _) (fun n => ae_of_all _ (hbound n)) hlim
  simpa only [integral_zero] using hdc

/-- A fixed-time observation of the continuous reconstruction is a measurable
function of rational coordinates, and all rational approximating sequences
converge to it on the full support. This is the measurable descent step in the
Q2 consequence of Dynkin §9.2; identification with the raw real-time observation
is a separate prediction obligation. -/
theorem exists_measurable_rational_observation_limit {E : Type*}
    [TopologicalSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
    (P : ProbabilityMeasure (ProcessPath (fun _ : ℝ => E)))
    (hD : (P.map rationalSkeleton : Measure (ProcessPath (fun _ : ℚ => E)))
      (range (continuousPathSkeleton (E := E))) = 1)
    (b : BoundedContinuousFunction E ℝ) (t : ℝ) :
    ∃ g : ProcessPath (fun _ : ℚ => E) → ℝ, Measurable g ∧
      (∀ f : ContinuousMarkovPath E, g (continuousPathSkeleton f) = b (f t)) ∧
      ∀ u : ℕ → ℚ, Tendsto (fun n => (u n : ℝ)) atTop (𝓝 t) →
        ∀ᵐ ω ∂(P : Measure _), Tendsto (fun n => b (ω (u n : ℝ))) atTop
          (𝓝 (g (rationalSkeleton ω))) := by
  -- Extend the continuous-path observation through the Borel rational embedding.
  have hmeas : Measurable (fun f : ContinuousMarkovPath E => b (f t)) :=
    b.continuous.measurable.comp (ContinuousMap.measurable_eval t)
  obtain ⟨g, hg, hgf⟩ := continuousPathSkeleton_measurableEmbedding.exists_measurable_extend
    hmeas (fun _ => inferInstance)
  have hvalue (f : ContinuousMarkovPath E) :
      g (continuousPathSkeleton f) = b (f t) := congrFun hgf f
  refine ⟨g, hg, hvalue, ?_⟩
  intro u hu
  -- On the full rational support, use continuity of its reconstruction.
  filter_upwards [realTime_ae_rationalSkeleton_mem_continuous_range P hD] with ω hω
  obtain ⟨f, hf⟩ := hω
  have heq (q : ℚ) : f (q : ℝ) = ω (q : ℝ) := congrFun hf q
  have hobs := (b.continuous.comp f.continuous).continuousAt.tendsto.comp hu
  rw [← hf, hvalue]
  simpa only [Function.comp_def, heq] using hobs

end ExtremeDecomposition

end
