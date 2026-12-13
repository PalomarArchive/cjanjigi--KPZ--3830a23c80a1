module

public import PathLaws.Frozen.KM.OCYGibbs.IsStochasticallyDominated
public import PathLaws.Measure.FiniteEvaluationOrder
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

@[expose] public section

open MeasureTheory

namespace PathLaws

/-- The joint law at a finite list of times on a compact interval, used in the
general continuous-path limit step for CH `QMthm`. Repeated times are allowed. -/
noncomputable def finiteSegmentLaw {a b : ℝ} (n : ℕ) (x : Fin n → Set.Icc a b)
    (μ : ProbabilityMeasure C(Set.Icc a b, ℝ)) : ProbabilityMeasure (Fin n → ℝ) :=
  μ.map (fun p i => p (x i))

/-- The topology of joint finite-dimensional distributions on pairs of
continuous-path laws, for the order-limit step in CH `QMthm` and CGH `p.locreg`.
Each finite list is tested in its joint vector law, with the usual weak topology. -/
@[instance_reducible]
noncomputable def jointFiniteDimensionalLawTopology (a b : ℝ) :
    TopologicalSpace
      (ProbabilityMeasure C(Set.Icc a b, ℝ) × ProbabilityMeasure C(Set.Icc a b, ℝ)) :=
  ⨅ (n : ℕ) (x : Fin n → Set.Icc a b),
    TopologicalSpace.induced
      (fun q : ProbabilityMeasure C(Set.Icc a b, ℝ) ×
          ProbabilityMeasure C(Set.Icc a b, ℝ) =>
        (finiteSegmentLaw n x q.1, finiteSegmentLaw n x q.2)) inferInstance

/-- The general order-limit step for CH `QMthm` and CGH `p.locreg`:
stochastic domination is closed under joint finite-dimensional convergence
when both limiting laws are supported on continuous paths. Closedness states
the passage-to-the-limit theorem without a paper-specific convergence premise. -/
theorem isClosed_is_stochastically_dominated_finite_dimensional (a b : ℝ) :
    @IsClosed
      (ProbabilityMeasure C(Set.Icc a b, ℝ) × ProbabilityMeasure C(Set.Icc a b, ℝ))
      (jointFiniteDimensionalLawTopology a b)
      {q | is_stochastically_dominated q.1.toMeasure q.2.toMeasure} := by
  classical
  let _ : TopologicalSpace
      (ProbabilityMeasure C(Set.Icc a b, ℝ) × ProbabilityMeasure C(Set.Icc a b, ℝ)) := by
    letI := jointFiniteDimensionalLawTopology a b
    exact inferInstance
  -- Each finite evaluation is continuous, and integration transfers along its law.
  have heval (n : ℕ) (x : Fin n → Set.Icc a b) :
      Continuous (fun p : C(Set.Icc a b, ℝ) => fun i => p (x i)) := by
    fun_prop
  have hmap (n : ℕ) (x : Fin n → Set.Icc a b)
      (μ : ProbabilityMeasure C(Set.Icc a b, ℝ)) (f : C((Fin n → ℝ), ℝ)) :
      (∫ v, f v ∂(finiteSegmentLaw n x μ)) =
        ∫ p : C(Set.Icc a b, ℝ), f (fun i => p (x i)) ∂(μ : Measure C(Set.Icc a b, ℝ)) := by
    exact integral_map (heval n x).measurable.aemeasurable f.continuous.aestronglyMeasurable
  -- Finite vector tests characterize the path order by the accepted reconstruction theorem.
  have hcharacter : {q : ProbabilityMeasure C(Set.Icc a b, ℝ) ×
      ProbabilityMeasure C(Set.Icc a b, ℝ) |
      is_stochastically_dominated q.1.toMeasure q.2.toMeasure} =
      ⋂ (n : ℕ) (x : Fin n → Set.Icc a b) (f : C((Fin n → ℝ), ℝ))
        (_ : ∃ C : ℝ, ∀ v, |f v| ≤ C) (_ : Monotone f),
        {q | (∫ v, f v ∂(finiteSegmentLaw n x q.1)) ≤
          ∫ v, f v ∂(finiteSegmentLaw n x q.2)} := by
    ext q
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    constructor
    · intro h n x f hb hm
      rw [hmap, hmap]
      exact (h _ (f.continuous.comp (heval n x)).measurable
        (by obtain ⟨C, hC⟩ := hb; exact ⟨C, fun p => hC _⟩)
        (fun p r hpr => hm (fun i => hpr (x i)))).2.2
    · intro h
      apply integral_increasing_borel_path_test_le_of_finite_evaluations q.1 q.2
      intro n x f hb hm
      obtain ⟨C, hC⟩ := hb
      have hint (μ : ProbabilityMeasure C(Set.Icc a b, ℝ)) :
          Integrable (fun p : C(Set.Icc a b, ℝ) => f (fun i => p (x i))) μ :=
        (integrable_const C).mono' (f.continuous.comp (heval n x)).measurable.aestronglyMeasurable
          (ae_of_all (μ : Measure C(Set.Icc a b, ℝ))
            (fun p => (Real.norm_eq_abs _).symm ▸ hC _))
      refine ⟨hint q.1, hint q.2, ?_⟩
      simpa only [hmap] using h n x f ⟨C, hC⟩ hm
  rw [hcharacter]
  -- The topology makes every pair of vector-law projections continuous.
  apply isClosed_iInter; intro n
  apply isClosed_iInter; intro x
  apply isClosed_iInter; intro f
  apply isClosed_iInter; intro hb
  apply isClosed_iInter; intro _
  have hproj : Continuous (fun q : ProbabilityMeasure C(Set.Icc a b, ℝ) ×
      ProbabilityMeasure C(Set.Icc a b, ℝ) =>
      (finiteSegmentLaw n x q.1, finiteSegmentLaw n x q.2)) := by
    exact continuous_iInf_dom (continuous_iInf_dom continuous_induced_dom)
  obtain ⟨C, hC⟩ := hb
  -- Bounded continuous expectations vary continuously in the weak vector-law topology.
  let F : BoundedContinuousFunction (Fin n → ℝ) ℝ :=
    BoundedContinuousFunction.mkOfBound f (2 * C) (by
    intro v w
    calc
      dist (f v) (f w) ≤ |f v| + |f w| := by simpa only [Real.dist_eq] using abs_sub (f v) (f w)
      _ ≤ 2 * C := by linarith [hC v, hC w])
  have hcont := ProbabilityMeasure.continuous_integral_boundedContinuousFunction F
  exact isClosed_le (hcont.comp (continuous_fst.comp hproj))
    (hcont.comp (continuous_snd.comp hproj))

end PathLaws
