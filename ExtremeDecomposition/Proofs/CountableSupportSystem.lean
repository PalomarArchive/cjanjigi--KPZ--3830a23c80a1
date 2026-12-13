module

public import ExtremeDecomposition.Proofs.CountableSupportSystemAux

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology ENNReal

namespace ExtremeDecomposition

/-- Dynkin §4.2.A, countable branch: limits of singleton masses away from a
chosen point extend to a probability by putting the residual mass at that point. -/
theorem countable_support_limit {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (o : Ω) :
    HasSupportLimitProperty
      ({fun _ : Ω => (1 : ℝ)} ∪
        (fun x : {x : Ω // x ≠ o} => ({x.val} : Set Ω).indicator (fun _ => (1 : ℝ))) ''
          Set.univ) := by
  classical
  intro μ l hl
  let t (x : Ω) : Ω → ℝ := ({x} : Set Ω).indicator (fun _ => (1 : ℝ))
  let a (x : {x : Ω // x ≠ o}) : ℝ := l (t x.val)
  have ht (x : {x : Ω // x ≠ o}) := hl (t x.val)
    (Or.inr ⟨x, Set.mem_univ _, rfl⟩)
  have hint (n : ℕ) (x : Ω) : ∫ ω, t x ω ∂(μ n : Measure Ω) =
      (μ n : Measure Ω).real {x} := integral_indicator_one (measurableSet_singleton x)
  -- Nonnegativity and the finite-sum probability bound pass to the moment limits.
  have ha (x : {x : Ω // x ≠ o}) : 0 ≤ a x := by
    apply ge_of_tendsto (ht x).2
    exact Filter.Eventually.of_forall (fun n => by rw [hint]; exact measureReal_nonneg)
  have hfinite (s : Finset {x : Ω // x ≠ o}) : ∑ x ∈ s, a x ≤ 1 := by
    apply le_of_tendsto (tendsto_finsetSum s (fun x _ => (ht x).2))
    refine Filter.Eventually.of_forall (fun n => ?_)
    simp_rw [hint]
    have hsum : (∑ x ∈ s, (μ n : Measure Ω).real {x.val}) =
        (μ n : Measure Ω).real (s.image Subtype.val) := by
      rw [← sum_measureReal_singleton]
      exact (Finset.sum_image (s := s) (g := Subtype.val)
        (f := fun x : Ω => (μ n : Measure Ω).real {x})
        (fun _ _ _ _ h => Subtype.ext h)).symm
    rw [hsum]
    exact measureReal_le_one
  have hsum : Summable a := summable_of_sum_le ha hfinite
  have htotal : (∑' x, a x) ≤ 1 := Real.tsum_le_of_sum_le ha hfinite
  have htotal0 : 0 ≤ ∑' x, a x := tsum_nonneg ha
  -- The singleton masses form a subprobability, and the base point takes its remainder.
  let m : Measure Ω := Measure.sum (fun x : {x : Ω // x ≠ o} =>
    ENNReal.ofReal (a x) • Measure.dirac x.val)
  have hmass : m Set.univ = ENNReal.ofReal (∑' x, a x) := by
    simp only [m, Measure.sum_apply _ MeasurableSet.univ, Measure.smul_apply,
      Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
    exact (ENNReal.ofReal_tsum_of_nonneg ha hsum).symm
  let νm : Measure Ω := ENNReal.ofReal (1 - ∑' x, a x) • Measure.dirac o + m
  have hprob : IsProbabilityMeasure νm := by
    constructor
    change (ENNReal.ofReal (1 - ∑' x, a x) • Measure.dirac o + m) Set.univ = 1
    rw [Measure.add_apply, Measure.smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _),
      smul_eq_mul, mul_one, hmass, ← ENNReal.ofReal_add (sub_nonneg.mpr htotal) htotal0]
    simp
  have := hprob
  let ν : ProbabilityMeasure Ω := ⟨νm, hprob⟩
  have hsingle (x : {x : Ω // x ≠ o}) : νm {x.val} = ENNReal.ofReal (a x) := by
    have hzero (y : {x : Ω // x ≠ o}) (hy : y ≠ x) :
        (ENNReal.ofReal (a y) • Measure.dirac y.val) {x.val} = 0 := by
      have hne : y.val ≠ x.val := fun h => hy (Subtype.ext h)
      simp [Measure.smul_apply, Measure.dirac_apply', hne]
    have hbase : (Measure.dirac o) {x.val} = 0 := by
      simp [Measure.dirac_apply', Ne.symm x.property]
    dsimp only [νm]
    rw [Measure.add_apply, Measure.smul_apply, hbase, smul_eq_mul, mul_zero, zero_add,
      Measure.sum_apply _ (measurableSet_singleton _), tsum_eq_single x hzero]
    simp [Measure.smul_apply, Measure.dirac_apply']
  -- The constructed probability realizes both the constant and the singleton limits.
  refine ⟨ν, ?_⟩
  intro f hf
  rcases hf with hf | ⟨x, _, rfl⟩
  · rcases hf with rfl
    refine ⟨integrable_const 1, ?_⟩
    have hone := (hl (fun _ : Ω => (1 : ℝ)) (Or.inl rfl)).2
    have heq : l (fun _ : Ω => (1 : ℝ)) = 1 := by
      apply tendsto_nhds_unique hone
      simpa only [integral_const, probReal_univ, smul_eq_mul, one_mul] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1))
    simpa using heq
  · refine ⟨(integrable_const 1).indicator (measurableSet_singleton x.val), ?_⟩
    change a x = ∫ ω, ({x.val} : Set Ω).indicator (fun _ => (1 : ℝ)) ω ∂νm
    have hi : (∫ ω, ({x.val} : Set Ω).indicator (fun _ => (1 : ℝ)) ω ∂νm) =
        νm.real {x.val} := integral_indicator_one (measurableSet_singleton x.val)
    rw [hi]
    change a x = (νm {x.val}).toReal
    rw [hsingle, ENNReal.toReal_ofReal (ha x)]

/-- Dynkin §4.2, countable branch: a countable measurable space with measurable
singletons is a B-space. The tests are the constant one and the singleton
indicators away from a chosen point. -/
theorem isBSpace_of_countable_measurableSingletons {Ω : Type*} [MeasurableSpace Ω]
    [Countable Ω] [MeasurableSingletonClass Ω] : IsBSpace Ω := by
  classical
  rcases isEmpty_or_nonempty Ω with hΩ | hΩ
  · have := hΩ
    -- The constant test suffices on the empty space, where no probability exists.
    refine ⟨{fun _ : Ω => (1 : ℝ)}, Set.countable_singleton _, ?_, ?_, ?_⟩
    · intro f hf
      rcases hf with rfl
      exact ⟨measurable_const, 1, fun ω => isEmptyElim ω⟩
    · intro μ _ _
      have h : (μ 0 : Measure Ω) Set.univ = 1 := measure_univ
      rw [Set.univ_eq_empty_iff.mpr hΩ, measure_empty] at h
      exact (zero_ne_one h).elim
    · intro H hW _ _ _ f _
      have heq : f = fun _ : Ω => (1 : ℝ) := funext (fun ω => isEmptyElim ω)
      rw [heq]
      exact hW (Set.mem_singleton _)
  · let o : Ω := Classical.choice hΩ
    let W : Set (Ω → ℝ) := {fun _ : Ω => (1 : ℝ)} ∪
      (fun x : {x : Ω // x ≠ o} => ({x.val} : Set Ω).indicator (fun _ => (1 : ℝ))) ''
        Set.univ
    refine ⟨W, ?_, ?_, countable_support_limit o, countable_support_closure o⟩
    · exact (Set.countable_singleton _).union ((Set.to_countable _).image _)
    · intro f hf
      rcases hf with hf | ⟨x, _, rfl⟩
      · rcases hf with rfl
        exact ⟨measurable_const, 1, fun _ => by norm_num⟩
      · refine ⟨measurable_const.indicator (measurableSet_singleton _), 1, fun ω => ?_⟩
        by_cases hω : ω ∈ ({x.val} : Set Ω) <;> simp [hω]

end ExtremeDecomposition

end
