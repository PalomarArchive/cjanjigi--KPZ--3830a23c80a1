module

public import KPZHorizon.Zhang.BurkeFreeEnergyAux

@[expose] public section

/-!
# Zhang's free-energy identities

Removal of mollification at terminal level one in Z, `thm:multilevel-identity`.
The pairing-kernel limits and expectation estimates are imported from the
merged Burke modules.
-/

open MeasureTheory ProbabilityTheory Filter Set
open PathLaws PathLaws.StationaryOneLevel GaussianAnalysis
open scoped Topology ENNReal NNReal

namespace KPZHorizon.Zhang

namespace BurkeLayer

/-- The deterministic bound on mollified expected derivatives survives the
pointwise limit, so the expected product is continuous everywhere;
Z, proof of `thm:multilevel-identity`. -/
theorem expected_product_continuous {β : PositiveReal} {φ : RealMollifier}
    (P : Measure (Model β φ.toFun)) [IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun M => originalPath M i) P)
    (hind : IndepFun (fun M => originalPath M 0) (fun M => originalPath M 1) P)
    {m : ℕ} (hm : 1 ≤ m) (y : Fin m → ℝ) (k : Fin m → Fin 2) (test : BoundedGradientTest m) :
    (∀ x : ℝ, Integrable (fun M => test.val (freeEnergyVector M 0 y k) * F M 0 x 0) P) ∧
    Continuous (fun x => ∫ M, test.val (freeEnergyVector M 0 y k) * F M 0 x 0 ∂P) := by
  refine ⟨integrable_free_energy_test_product P hB hind y k test, ?_⟩
  have : NeBot mollificationLimit := smoothing_filter_neBot
  obtain ⟨_, C, hC, hb⟩ := testPartial_regular_bound test
  let B : ℝ≥0 := ⟨∑ _j : Fin m, C * 3, Finset.sum_nonneg fun _ _ => mul_nonneg hC (by norm_num)⟩
  let A (ε : ℝ≥0) (u : ℝ) := ∫ M, test.val (freeEnergyVector M ε y k) * F M ε u 0 ∂P
  have hLip (ε : PositiveReal) : LipschitzWith B (A ⟨ε.val, ε.property.le⟩) := by
    obtain ⟨hpair, hi⟩ := mollified_ibp_provider P hB hind hm y k test ε
    have hbound (x : ℝ) : ‖deriv (A ⟨ε.val, ε.property.le⟩) x‖ ≤ (B : ℝ) := by
      rw [(hi x).2.2.deriv]
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro j _
      apply (norm_integral_le_of_norm_le_const (C := C * 3) ?_).trans_eq
        (by simp only [probReal_univ, mul_one])
      exact Eventually.of_forall fun M => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hb j _)
          (abs_pairingKernel_le_three M ε x (y j) (k j) _) (abs_nonneg _) hC
    apply lipschitzWith_of_nnnorm_deriv_le (fun x => (hi x).2.2.differentiableAt)
    intro x
    exact_mod_cast hbound x
  have hLip0 : LipschitzWith B (A 0) := by
    intro u v
    have ht := (energy_product_tendsto P hB y k test u).2.2.edist
      (energy_product_tendsto P hB y k test v).2.2
    exact le_of_tendsto ht (Eventually.of_forall fun ε => hLip ε u v)
  exact hLip0.continuous

/-- Uniform convergence on a compact neighborhood exchanges the smoothing
limit and the derivative away from all marks;
Z, `eq:uniform-derivative-limit`. -/
theorem expected_derivative_away_marks {β : PositiveReal} {φ : RealMollifier}
    (P : Measure (Model β φ.toFun)) [IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun M => originalPath M i) P)
    (hind : IndepFun (fun M => originalPath M 0) (fun M => originalPath M 1) P)
    {m : ℕ} (hm : 1 ≤ m) (y : Fin m → ℝ) (k : Fin m → Fin 2) (test : BoundedGradientTest m)
    (x : ℝ) (hx : ∀ j, x ≠ y j) :
    (∀ u : ℝ, Integrable (fun M => test.val (freeEnergyVector M 0 y k) * F M 0 u 0) P) ∧
    (∀ j, Integrable (fun M => testPartial test j (freeEnergyVector M 0 y k) *
      limitKernel M (k j) x (y j)) P) ∧
    HasDerivAt (fun u => ∫ M, test.val (freeEnergyVector M 0 y k) * F M 0 u 0 ∂P)
      (∑ j, ∫ M, testPartial test j (freeEnergyVector M 0 y k) * limitKernel M (k j) x (y j) ∂P) x := by
  classical
  refine ⟨integrable_free_energy_test_product P hB hind y k test,
    fun j => integrable_testPartial_limitKernel P y k test j x, ?_⟩
  have : NeBot mollificationLimit := smoothing_filter_neBot
  have hU : (Set.range y)ᶜ ∈ 𝓝 x := (Set.finite_range y).isClosed.isOpen_compl.mem_nhds
    (by rintro ⟨j, hj⟩; exact hx j hj.symm)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hU
  let I := Icc (x - δ / 2) (x + δ / 2)
  have hI : I ∈ 𝓝 x := Icc_mem_nhds (by linarith only [hδ]) (by linarith only [hδ])
  have hIy (j : Fin m) : y j ∉ I := by
    intro hj
    have hd : |y j - x| ≤ δ / 2 := abs_le.mpr ⟨by linarith only [hj.1], by linarith only [hj.2]⟩
    have hmem : y j ∈ Metric.ball x δ := by
      rw [Metric.mem_ball, Real.dist_eq]
      exact hd.trans_lt (half_lt_self hδ)
    exact hball hmem ⟨j, rfl⟩
  let A (ε : PositiveReal) (u : ℝ) := ∫ M,
    test.val (freeEnergyVector M ⟨ε.val, ε.property.le⟩ y k) * F M ⟨ε.val, ε.property.le⟩ u 0 ∂P
  let D (j : Fin m) (ε : PositiveReal) (u : ℝ) := ∫ M,
    testPartial test j (freeEnergyVector M ⟨ε.val, ε.property.le⟩ y k) *
      mollifiedCovarianceKernel M ε (k j) u (y j) ∂P
  let L (j : Fin m) (u : ℝ) := ∫ M, testPartial test j (freeEnergyVector M 0 y k) *
    limitKernel M (k j) u (y j) ∂P
  have hsum (s : Finset (Fin m)) : TendstoUniformlyOn
      (fun ε u => ∑ j ∈ s, D j ε u) (fun u => ∑ j ∈ s, L j u) mollificationLimit I := by
    induction s using Finset.induction_on with
    | empty =>
      apply Metric.tendstoUniformlyOn_iff.mpr
      intro η hη
      exact Eventually.of_forall fun _ u _ => by simpa only [Finset.sum_empty, dist_self] using hη
    | @insert j s hj ih =>
      simpa only [D, L, mollifiedCovarianceKernel, Finset.sum_insert, hj,
        not_false_eq_true, Pi.add_apply] using!
        (partial_kernel_uniform_limit P hB hind y k test j I isCompact_Icc (hIy j)).2.2.add ih
  have hderiv (ε : PositiveReal) (u : ℝ) : HasDerivAt (A ε) (∑ j, D j ε u) u := by
    obtain ⟨_, hi⟩ := mollified_ibp_provider P hB hind hm y k test ε
    exact (hi u).2.2
  apply hasDerivAt_of_tendstoUniformlyOnFilter
    ((hsum Finset.univ).tendstoUniformlyOnFilter.mono_right (le_principal_iff.mpr hI))
    (Eventually.of_forall fun q => hderiv q.1 q.2)
  exact Eventually.of_forall fun u => (energy_product_tendsto P hB y k test u).2.2

end BurkeLayer

/-- The continuous limiting derivative equals the entrance-probability
expression, also at positive-level coincidences; Z, `eq:multilevel-identity`. -/
theorem free_energy_identity_off_provider {β : PositiveReal} {φ : RealMollifier}
    (P : Measure (Model β φ.toFun)) [IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun M => originalPath M i) P)
    (hind : IndepFun (fun M => originalPath M 0) (fun M => originalPath M 1) P)
    {m : ℕ} (hm : 1 ≤ m)
    (y : Fin m → ℝ) (k : Fin m → Fin 2) (test : BoundedGradientTest m)
    (x : ℝ) (hx : ∀ j, k j = 0 → x ≠ y j) :
    (∀ u : ℝ, Integrable (fun M => test.val (freeEnergyVector M 0 y k) * F M 0 u 0) P) ∧
    (∀ j, Integrable (fun M => testPartial test j (freeEnergyVector M 0 y k) *
      limitKernel M (k j) x (y j)) P) ∧
    HasDerivAt (fun u => ∫ M, test.val (freeEnergyVector M 0 y k) * F M 0 u 0 ∂P)
      (∑ j, ∫ M, testPartial test j (freeEnergyVector M 0 y k) *
        limitKernel M (k j) x (y j) ∂P) x := by
  refine ⟨integrable_free_energy_test_product P hB hind y k test,
    fun j => integrable_testPartial_limitKernel P y k test j x, ?_⟩
  let A (u : ℝ) := ∫ M, test.val (freeEnergyVector M 0 y k) * F M 0 u 0 ∂P
  let D (u : ℝ) := ∑ j, ∫ M, testPartial test j (freeEnergyVector M 0 y k) *
    limitKernel M (k j) u (y j) ∂P
  let U := (levelZeroMarks y k)ᶜ
  have hf : Set.Finite (levelZeroMarks y k) := (Set.finite_range y).subset (by
    rintro u ⟨j, _, hj⟩; exact ⟨j, hj⟩)
  have hU : IsOpen U := hf.isClosed.isOpen_compl
  have hxU : x ∈ U := by rintro ⟨j, hj, he⟩; exact hx j hj he.symm
  have hD : ContinuousOn D U := by
    intro u hu
    exact (BurkeLayer.expected_kernel_continuousAt P hB y k test u
      (fun j hj he => hu ⟨j, hj, he.symm⟩)).2.continuousWithinAt
  have hA : Continuous A := (BurkeLayer.expected_product_continuous P hB hind hm y k test).2
  let S := Set.range y \ {x}
  have hS : Sᶜ ∈ 𝓝 x := (Set.finite_range y).sdiff.isClosed.isOpen_compl.mem_nhds
    (by rintro ⟨_, h⟩; exact h rfl)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (inter_mem hS (hU.mem_nhds hxU))
  let I := Icc (x - δ / 2) (x + δ / 2)
  have hI : I ∈ 𝓝 x := Icc_mem_nhds (by linarith) (by linarith)
  have hIV : I ⊆ Sᶜ ∩ U := by
    intro u hu
    apply hball
    rw [Metric.mem_ball, Real.dist_eq]
    exact (abs_le.mpr ⟨by linarith only [hu.1], by linarith only [hu.2]⟩).trans_lt
      (half_lt_self hδ)
  have hxI : x ∈ I := ⟨by linarith, by linarith⟩
  -- Integrate the known identity from either side up to the marked endpoint.
  have hFTC : ∀ᶠ u in 𝓝 x, A u = A x + ∫ t in x..u, D t := by
    filter_upwards [hI] with u hu
    have hsub := uIcc_subset_Icc hxI hu
    have hint : IntervalIntegrable D volume x u :=
      (hD.mono (fun t ht => (hIV (hsub ht)).2)).intervalIntegrable
    have he := intervalIntegral.integral_eq_sub_of_hasDeriv_right
      hA.continuousOn (fun v hv => ?_) hint
    · linarith only [he]
    · have hvx : v ≠ x := by
        rcases le_total x u with h | h
        · exact (show x < v by simpa only [min_eq_left h] using hv.1).ne'
        · exact (show v < x by simpa only [max_eq_left h] using hv.2).ne
      have hvI := hsub (mem_Icc_of_Ioo hv)
      have haway (j : Fin m) : v ≠ y j := by
        intro he
        exact (hIV hvI).1 ⟨⟨j, he.symm⟩, hvx⟩
      exact (BurkeLayer.expected_derivative_away_marks P hB hind hm y k test v haway).2.2.hasDerivWithinAt
  -- The primitive of the continuous right-hand side has the common derivative.
  have hmD := hD.stronglyMeasurable_of_countable_compl (by simpa only [U, compl_compl] using hf.countable)
  have hd := intervalIntegral.integral_hasDerivAt_right (IntervalIntegrable.refl (a := x))
    hmD.stronglyMeasurableAtFilter (hD.continuousAt (hU.mem_nhds hxU))
  exact (hd.const_add (A x)).congr_of_eventuallyEq hFTC

/-- The expected product has a continuous derivative away from level-zero
marks; Z, `thm:multilevel-identity`, including its coincidence extension. -/
theorem free_energy_identity_regular_provider {β : PositiveReal} {φ : RealMollifier}
    (P : Measure (Model β φ.toFun)) [IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun M => originalPath M i) P)
    (hind : IndepFun (fun M => originalPath M 0) (fun M => originalPath M 1) P)
    {m : ℕ} (hm : 1 ≤ m)
    (y : Fin m → ℝ) (k : Fin m → Fin 2) (test : BoundedGradientTest m) :
    (∀ x : ℝ, Integrable (fun M => test.val (freeEnergyVector M 0 y k) * F M 0 x 0) P) ∧
    ContDiffOn ℝ 1 (fun x => ∫ M, test.val (freeEnergyVector M 0 y k) * F M 0 x 0 ∂P)
      (levelZeroMarks y k)ᶜ := by
  let U := (levelZeroMarks y k)ᶜ
  have hf : Set.Finite (levelZeroMarks y k) := (Set.finite_range y).subset (by
    rintro u ⟨j, _, hj⟩
    exact ⟨j, hj⟩)
  have hU : IsOpen U := hf.isClosed.isOpen_compl
  have hx (u : ℝ) (hu : u ∈ U) : ∀ j, k j = 0 → u ≠ y j := by
    intro j hj h
    exact hu ⟨j, hj, h.symm⟩
  have hd (u : ℝ) (hu : u ∈ U) :=
    (free_energy_identity_off_provider P hB hind hm y k test u (hx u hu)).2.2
  refine ⟨integrable_free_energy_test_product P hB hind y k test, ?_⟩
  apply (contDiffOn_one_iff_derivWithin hU.uniqueDiffOn).mpr
  refine ⟨fun u hu => (hd u hu).differentiableAt.differentiableWithinAt, ?_⟩
  have hc : ContinuousOn (fun u => ∑ j, ∫ M,
      testPartial test j (freeEnergyVector M 0 y k) * limitKernel M (k j) u (y j) ∂P) U :=
    fun u hu => (BurkeLayer.expected_kernel_continuousAt P hB y k test u (hx u hu)).2.continuousWithinAt
  apply hc.congr
  intro u hu
  exact (hd u hu).hasDerivWithinAt.derivWithin (hU.uniqueDiffOn u hu)

/-- Even mollification gives the coincidence identity in Z,
`eq:multilevel-diagonal`. -/
theorem free_energy_identity_diagonal_provider {β : PositiveReal} {φ : RealMollifier}
    (P : Measure (Model β φ.toFun)) [IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun M => originalPath M i) P)
    (hind : IndepFun (fun M => originalPath M 0) (fun M => originalPath M 1) P)
    {m : ℕ} (hm : 1 ≤ m)
    (y : Fin m → ℝ) (k : Fin m → Fin 2) (test : BoundedGradientTest m)
    (r : Fin m) (x : ℝ) (hxr : x = y r) :
    (∀ ε : PositiveReal, Integrable (fun M =>
      test.val (freeEnergyVector M ⟨ε.val, ε.property.le⟩ y k) *
        deriv (fun u => F M ⟨ε.val, ε.property.le⟩ u 0) x) P) ∧
    (∀ j, Integrable (fun M => testPartial test j (freeEnergyVector M 0 y k) *
      limitKernel M (k j) x (y j)) P) ∧
    Tendsto (fun ε : PositiveReal => ∫ M,
      test.val (freeEnergyVector M ⟨ε.val, ε.property.le⟩ y k) *
        deriv (fun u => F M ⟨ε.val, ε.property.le⟩ u 0) x ∂P)
      mollificationLimit (𝓝 (∑ j, ∫ M,
        testPartial test j (freeEnergyVector M 0 y k) * limitKernel M (k j) x (y j) ∂P)) := by
  have _ := hxr
  let K (j : Fin m) (ε : PositiveReal) (M : Model β φ.toFun) :=
    mollifiedCovarianceKernel M ε (k j) x (y j)
  -- Use the diagonal limit exactly at coincidences and the off-diagonal limit elsewhere.
  have hlimit (j : Fin m) : ∀ᵐ M ∂P,
      Tendsto (fun ε => K j ε M) mollificationLimit (𝓝 (limitKernel M (k j) x (y j))) := by
    by_cases hj : y j = x
    · obtain ⟨hpair, he, _⟩ := covariance_kernel_limit_diagonal_provider P hB hind (k j) {x}
        isCompact_singleton
      filter_upwards [he] with M hM
      have ht := BurkeLayer.kernel_tendsto_of_singleton_error
        (fun ε u => pairingKernel M ⟨ε.val, ε.property.le⟩ (k j) u u
          ⟨psi φ ε, hpair M ε u⟩) (fun u => limitKernel M (k j) u u) x hM
      simpa only [K, mollifiedCovarianceKernel, pairingKernel, hj] using ht
    · obtain ⟨hpair, he, _⟩ := covariance_kernel_limit_off_provider P hB hind (k j) (y j) {x}
        isCompact_singleton (by simpa only [mem_singleton_iff] using hj)
      filter_upwards [he] with M hM
      exact BurkeLayer.kernel_tendsto_of_singleton_error
        (fun ε u => pairingKernel M ⟨ε.val, ε.property.le⟩ (k j) u (y j)
          ⟨psi φ ε, hpair M ε u (y j) (k j)⟩)
        (fun u => limitKernel M (k j) u (y j)) x hM
  -- Bounded derivatives and kernels justify each expected product limit.
  have hentry (j : Fin m) := BurkeLayer.partial_kernel_expectation_limit P hB y k test j
    (K j) (fun M => limitKernel M (k j) x (y j))
    (fun ε => measurable_mollifiedCovarianceKernel ε (k j) x (y j))
    (fun ε M => pairingKernel_abs_le_three M ε (k j) x (y j) _) (hlimit j)
  have hderiv (ε : PositiveReal) :=
    (mollified_expected_derivative_provider P hB hind hm y k test ε).2 x
  refine ⟨fun ε => (hderiv ε).1, fun j => (hentry j).2.1, ?_⟩
  -- Identify the mollified expected derivative by the already proved IBP formula.
  have hidentity (ε : PositiveReal) :
      (∫ M, test.val (freeEnergyVector M ⟨ε.val, ε.property.le⟩ y k) *
        deriv (fun u => F M ⟨ε.val, ε.property.le⟩ u 0) x ∂P) =
      ∑ j, ∫ M, testPartial test j (freeEnergyVector M ⟨ε.val, ε.property.le⟩ y k) *
        K j ε M ∂P := by
    obtain ⟨hpair, hi⟩ := mollified_ibp_provider P hB hind hm y k test ε
    exact (hderiv ε).2.unique (hi x).2.2
  have hsum := tendsto_finsetSum Finset.univ (fun j _ => (hentry j).2.2)
  exact hsum.congr' (Eventually.of_forall fun ε => (hidentity ε).symm)

end KPZHorizon.Zhang
