module

public import KPZErgodicity.General.Radon.TestRefinement
public import GreensCDRP.MeasureTheory.GaussianWeight
public import GreensCDRP.MeasureTheory.VagueLimit
public import GreensCDRP.Analysis.WeightedSeries
public import GreensCDRP.Topology.ICM.RationalAtoms
public import GreensCDRP.Topology.ICM.Basic
public import PathLaws.Topology.CompleteSeparableMetric
public import KPZErgodicity.Frozen.AppendixD.DPositiveRadon
public import GreensCDRP.Topology.MetricOfDist

/-!
The vague metric in `sec:quotient`: LF determination, complete coordinate limits
and rational atomic approximation.
-/

@[expose] public section

namespace KPZErgodicity.Measure

open MeasureTheory Filter Topology TopologicalSpace
open scoped CompactlySupported

/-- Signed LF approximation by differences of tests, for `sec:quotient`. -/
theorem QuotientTestFamily.exists_sub_approx (φ : QuotientTestFamily)
    (p : Seminorm ℝ C_c(ℝ, ℝ))
    (hp : ∀ k : ℕ, 1 ≤ k → ∃ C : ℝ, 0 ≤ C ∧
      ∀ g : C_c(ℝ, ℝ), tsupport g ⊆ Set.Icc (-(k : ℝ)) k →
        p g ≤ C * ‖g.toBoundedContinuousFunction‖)
    (ψ : C_c(ℝ, ℝ)) (ε : ℝ) (hε : 0 < ε) :
    ∃ i j, p (ψ - (φ.1 i - φ.1 j)) < ε := by
  -- Apply LF density separately to the positive and negative parts.
  obtain ⟨i, hi⟩ := φ.2.2.1 (ψ ⊔ 0) (fun x => le_max_right _ _) (ε / 2)
    (by positivity) p hp
  obtain ⟨j, hj⟩ := φ.2.2.1 ((-ψ) ⊔ 0) (fun x => le_max_right _ _) (ε / 2)
    (by positivity) p hp
  have heq : ψ - (φ.1 i - φ.1 j) =
      - (φ.1 i - (ψ ⊔ 0)) + (φ.1 j - ((-ψ) ⊔ 0)) := by
    ext x
    change ψ x - (φ.1 i x - φ.1 j x) =
      -(φ.1 i x - max (ψ x) 0) + (φ.1 j x - max (-ψ x) 0)
    linarith [max_zero_sub_eq_self (ψ x)]
  refine ⟨i, j, ?_⟩
  rw [heq]
  have h := map_add_le_add p (-(φ.1 i - (ψ ⊔ 0))) (φ.1 j - ((-ψ) ⊔ 0))
  rw [map_neg_eq_map] at h
  linarith

/-- Compact-window bound for integration, used in the LF argument of `sec:quotient`. -/
theorem integral_abs_le_window (ν : PositiveRadonMeasure) (g : C_c(ℝ, ℝ)) (k : ℕ)
    (hs : tsupport g ⊆ Set.Icc (-(k : ℝ)) k) :
    |(testIntegral ν g).1| ≤ ν.1.real (Set.Icc (-(k : ℝ)) k) *
      ‖g.toBoundedContinuousFunction‖ := by
  rw [(testIntegral ν g).2.2]
  have : IsFiniteMeasureOnCompacts ν.1 := ν.2
  have hi := (testIntegral ν g).2.1
  have h := GreensCDRP.abs_integral_sub_le_of_le_indicator hi
    (integrable_zero ℝ ℝ ν.1) (g := fun _ => 0) measurableSet_Icc isCompact_Icc.measure_lt_top.ne
    (ε := ‖g.toBoundedContinuousFunction‖) (fun x => by
      by_cases hx : x ∈ Set.Icc (-(k : ℝ)) k
      · rw [Set.indicator_of_mem hx, Pi.one_apply, mul_one, sub_zero]
        exact BoundedContinuousFunction.norm_coe_le_norm g.toBoundedContinuousFunction x
      · rw [Set.indicator_of_notMem hx, mul_zero,
          image_eq_zero_of_notMem_tsupport (fun h => hx (hs h))]
        simp only [sub_zero, abs_zero, le_refl])
  simpa only [integral_zero, sub_zero, mul_comm] using h

/-- Integration as a linear functional on compact tests, for `sec:quotient`. -/
noncomputable def radonIntegralLinearMap (ν : PositiveRadonMeasure) : C_c(ℝ, ℝ) →ₗ[ℝ] ℝ :=
  (@CompactlySupportedContinuousMap.integralPositiveLinearMap ℝ _ _ _ ν.1 ν.2).toLinearMap

/-- An LF-dense test family determines Radon measures, for `sec:quotient`. -/
theorem QuotientTestFamily.measure_eq (φ : QuotientTestFamily) (μ ν : PositiveRadonMeasure)
    (h : ∀ j, (testIntegral μ (φ.1 j)).1 = (testIntegral ν (φ.1 j)).1) : μ = ν := by
  let L := radonIntegralLinearMap μ - radonIntegralLinearMap ν
  let p := (normSeminorm ℝ ℝ).comp L
  have hp : ∀ k : ℕ, 1 ≤ k → ∃ C : ℝ, 0 ≤ C ∧
      ∀ g : C_c(ℝ, ℝ), tsupport g ⊆ Set.Icc (-(k : ℝ)) k →
        p g ≤ C * ‖g.toBoundedContinuousFunction‖ := by
    intro k _
    refine ⟨μ.1.real (Set.Icc (-(k : ℝ)) k) + ν.1.real (Set.Icc (-(k : ℝ)) k),
      add_nonneg measureReal_nonneg measureReal_nonneg, fun g hs => ?_⟩
    change |(∫ x, g x ∂μ.1) - ∫ x, g x ∂ν.1| ≤ _
    calc
      _ ≤ |∫ x, g x ∂μ.1| + |∫ x, g x ∂ν.1| := abs_sub _ _
      _ ≤ _ := by
        have hm := integral_abs_le_window μ g k hs
        have hn := integral_abs_le_window ν g k hs
        rw [(testIntegral μ g).2.2] at hm
        rw [(testIntegral ν g).2.2] at hn
        simpa only [add_mul] using add_le_add hm hn
  -- LF approximation makes the difference functional vanish on every signed test.
  have heq (ψ : C_c(ℝ, ℝ)) : L ψ = 0 := by
    apply abs_eq_zero.mp
    apply le_antisymm _ (abs_nonneg _)
    apply le_of_forall_pos_lt_add
    intro ε hε
    obtain ⟨i, j, hij⟩ := φ.exists_sub_approx p hp ψ ε hε
    have hi : L (φ.1 i) = 0 := sub_eq_zero.mpr (h i)
    have hj : L (φ.1 j) = 0 := sub_eq_zero.mpr (h j)
    change |L (ψ - (φ.1 i - φ.1 j))| < ε at hij
    rw [map_sub, map_sub, hi, hj, sub_self, sub_zero] at hij
    simpa only [zero_add] using hij
  apply Subtype.ext
  have : IsFiniteMeasureOnCompacts μ.1 := μ.2
  have : IsFiniteMeasureOnCompacts ν.1 := ν.2
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro ψ
  exact sub_eq_zero.mp (heq ψ)

/-- LF density approximates integrals uniformly over locally bounded families, for
`sec:quotient`; this replaces fixed-window approximation. -/
theorem QuotientTestFamily.exists_uniform_integral_sub_approx (φ : QuotientTestFamily)
    {ι : Type*} [Nonempty ι] (μ : ι → PositiveRadonMeasure)
    (hmass : ∀ k : ℕ, ∃ C : ℝ, ∀ n, (μ n).1.real (Set.Icc (-(k : ℝ)) k) ≤ C)
    (ψ : C_c(ℝ, ℝ)) (ε : ℝ) (hε : 0 < ε) :
    ∃ i j, ∀ n, |(testIntegral (μ n) (ψ - (φ.1 i - φ.1 j))).1| < ε := by
  let q : ι → Seminorm ℝ C_c(ℝ, ℝ) := fun n =>
    (normSeminorm ℝ ℝ).comp (radonIntegralLinearMap (μ n))
  have hbound (g : C_c(ℝ, ℝ)) : BddAbove (Set.range (fun n => q n g)) := by
    obtain ⟨k, _, hk⟩ := GreensCDRP.exists_nat_tsupport_subset_Icc g.hasCompactSupport
    obtain ⟨C, hC⟩ := hmass k
    refine ⟨C * ‖g.toBoundedContinuousFunction‖, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact (integral_abs_le_window (μ n) g k hk).trans
      (mul_le_mul_of_nonneg_right (hC n) (norm_nonneg _))
  have hq : BddAbove (Set.range q) := Seminorm.bddAbove_range_iff.mpr hbound
  let p : Seminorm ℝ C_c(ℝ, ℝ) := ⨆ n, q n
  have hp : ∀ k : ℕ, 1 ≤ k → ∃ C : ℝ, 0 ≤ C ∧
      ∀ g : C_c(ℝ, ℝ), tsupport g ⊆ Set.Icc (-(k : ℝ)) k →
        p g ≤ C * ‖g.toBoundedContinuousFunction‖ := by
    intro k _
    obtain ⟨C, hC⟩ := hmass k
    refine ⟨max C 0, le_max_right _ _, fun g hs => ?_⟩
    rw [show p g = ⨆ n, q n g from Seminorm.iSup_apply hq]
    apply ciSup_le
    intro n
    exact (integral_abs_le_window (μ n) g k hs).trans
      (mul_le_mul_of_nonneg_right ((hC n).trans (le_max_left _ _)) (norm_nonneg _))
  -- One approximant works simultaneously for all measures of the family.
  obtain ⟨i, j, hij⟩ := φ.exists_sub_approx p hp ψ ε hε
  refine ⟨i, j, fun n => lt_of_le_of_lt ?_ hij⟩
  change q n (ψ - (φ.1 i - φ.1 j)) ≤ p (ψ - (φ.1 i - φ.1 j))
  rw [show p (ψ - (φ.1 i - φ.1 j)) = ⨆ n, q n (ψ - (φ.1 i - φ.1 j)) from
    Seminorm.iSup_apply hq]
  exact le_ciSup (hbound _) n

/-- Coordinate Cauchyness extends to every compact test using LF density, for
`sec:quotient`. -/
theorem QuotientTestFamily.cauchySeq_integral (φ : QuotientTestFamily) (μ : ℕ → PositiveRadonMeasure)
    (hmass : ∀ k : ℕ, ∃ C : ℝ, ∀ n, (μ n).1.real (Set.Icc (-(k : ℝ)) k) ≤ C)
    (hc : ∀ j, CauchySeq fun n => (testIntegral (μ n) (φ.1 j)).1)
    (ψ : C_c(ℝ, ℝ)) : CauchySeq fun n => (testIntegral (μ n) ψ).1 := by
  apply GreensCDRP.cauchySeq_of_forall_approx
  intro ε hε
  obtain ⟨i, j, hij⟩ := φ.exists_uniform_integral_sub_approx μ hmass ψ ε hε
  obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete (hc i)
  obtain ⟨b, hb⟩ := cauchySeq_tendsto_of_complete (hc j)
  refine ⟨fun n => (testIntegral (μ n) (φ.1 i)).1 -
    (testIntegral (μ n) (φ.1 j)).1, (ha.sub hb).cauchySeq, fun n => ?_⟩
  have h := hij n
  change |radonIntegralLinearMap (μ n) (ψ - (φ.1 i - φ.1 j))| < ε at h
  rw [map_sub, map_sub] at h
  exact h.le

/-- Cauchy test coordinates bound every compact window, for `sec:quotient`. -/
theorem QuotientTestFamily.locally_bounded_of_cauchy (φ : QuotientTestFamily) (μ : ℕ → PositiveRadonMeasure)
    (hc : ∀ j, CauchySeq fun n => (testIntegral (μ n) (φ.1 j)).1) :
    ∀ k : ℕ, ∃ C : ℝ, ∀ n, (μ n).1.real (Set.Icc (-(k : ℝ)) k) ≤ C := by
  intro k
  obtain ⟨j, hj⟩ := compact_mass_cutoff φ (max k 1) (le_max_right _ _)
  obtain ⟨C, hC⟩ := GreensCDRP.exists_forall_le_of_cauchySeq (hc j)
  refine ⟨2 * C, fun n => ?_⟩
  have : IsFiniteMeasureOnCompacts (μ n).1 := (μ n).2
  have hk : (k : ℝ) ≤ (max k 1 : ℕ) := by exact_mod_cast le_max_left k 1
  have hs : Set.Icc (-(k : ℝ)) k ⊆ Set.Icc (-((max k 1 : ℕ) : ℝ)) (max k 1 : ℕ) := by
    intro x hx
    exact ⟨by linarith [hx.1], hx.2.trans hk⟩
  exact (measureReal_mono hs isCompact_Icc.measure_lt_top.ne).trans
    ((hj (μ n)).trans (mul_le_mul_of_nonneg_left (hC n) (by norm_num)))

/-- Coordinate convergence extends to every compact test using LF density, for
`sec:quotient`. -/
theorem QuotientTestFamily.tendsto_integral (φ : QuotientTestFamily) (μ : ℕ → PositiveRadonMeasure) (ν : PositiveRadonMeasure)
    (hc : ∀ j, Tendsto (fun n => (testIntegral (μ n) (φ.1 j)).1) atTop
      (𝓝 (testIntegral ν (φ.1 j)).1)) (ψ : C_c(ℝ, ℝ)) :
    Tendsto (fun n => (testIntegral (μ n) ψ).1) atTop (𝓝 (testIntegral ν ψ).1) := by
  have hm := φ.locally_bounded_of_cauchy μ (fun j => (hc j).cauchySeq)
  let ρ : ℕ ⊕ Unit → PositiveRadonMeasure := Sum.elim μ (fun _ => ν)
  have hρ : ∀ k : ℕ, ∃ C : ℝ, ∀ n, (ρ n).1.real (Set.Icc (-(k : ℝ)) k) ≤ C := by
    intro k
    obtain ⟨C, hC⟩ := hm k
    refine ⟨max C (ν.1.real (Set.Icc (-(k : ℝ)) k)), ?_⟩
    rintro (n | u)
    · exact (hC n).trans (le_max_left _ _)
    · exact le_max_right _ _
  apply GreensCDRP.tendsto_of_forall_approx
  intro ε hε
  obtain ⟨i, j, hij⟩ := φ.exists_uniform_integral_sub_approx ρ hρ ψ ε hε
  refine ⟨fun n => (testIntegral (μ n) (φ.1 i)).1 - (testIntegral (μ n) (φ.1 j)).1,
    (testIntegral ν (φ.1 i)).1 - (testIntegral ν (φ.1 j)).1, (hc i).sub (hc j), ?_, ?_⟩
  · intro n
    have h := hij (Sum.inl n)
    change |radonIntegralLinearMap (μ n) (ψ - (φ.1 i - φ.1 j))| < ε at h
    rw [map_sub, map_sub] at h
    exact h.le
  · have h := hij (Sum.inr ())
    change |radonIntegralLinearMap ν (ψ - (φ.1 i - φ.1 j))| < ε at h
    rw [map_sub, map_sub] at h
    exact h.le

/-- Coordinate Cauchyness yields a Radon vague limit, for `sec:quotient`. -/
theorem QuotientTestFamily.exists_vague_limit (φ : QuotientTestFamily) (μ : ℕ → PositiveRadonMeasure)
    (hc : ∀ j, CauchySeq fun n => (testIntegral (μ n) (φ.1 j)).1) :
    ∃ ν : PositiveRadonMeasure, ∀ ψ : C_c(ℝ, ℝ),
      Tendsto (fun n => (testIntegral (μ n) ψ).1) atTop (𝓝 (testIntegral ν ψ).1) := by
  have hm := φ.locally_bounded_of_cauchy μ hc
  -- Extend Cauchyness first, then reuse the existing Riesz construction.
  obtain ⟨ν, hν, hconv⟩ := GreensCDRP.exists_vague_limit_of_cauchySeq
    (fun n => (μ n).2) (fun ψ hψc hψs =>
      φ.cauchySeq_integral μ hm hc ⟨⟨ψ, hψc⟩, hψs⟩)
  exact ⟨⟨ν, hν⟩, fun ψ => hconv ψ ψ.continuous ψ.hasCompactSupport⟩


/-- Finite rational atomic measures as Radon measures, for `sec:quotient`. -/
noncomputable def rationalAtomicRadon (p : GreensCDRP.RationalAtomicData) : PositiveRadonMeasure :=
  ⟨GreensCDRP.rationalAtomicMeasure p,
    GreensCDRP.isFiniteMeasureOnCompacts_of_mem_icm_union_zero
      (GreensCDRP.rationalAtomicMeasure_mem p)⟩

/-- Finitely many compact-test integrals admit simultaneous rational atomic
approximation, for `sec:quotient`. -/
theorem exists_rationalAtomicRadon_approx (φ : QuotientTestFamily) (ν : PositiveRadonMeasure) (J : ℕ)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ p : GreensCDRP.RationalAtomicData, ∀ j : Fin J,
      |(testIntegral ν (φ.1 j)).1 -
        (testIntegral (rationalAtomicRadon p) (φ.1 j)).1| < ε := by
  -- Restrict to one window containing the finitely many test supports.
  have hcomp : IsCompact (⋃ j : Fin J, tsupport (φ.1 j)) :=
    isCompact_iUnion fun j => (φ.1 j).hasCompactSupport.isCompact
  obtain ⟨k, hk⟩ := GreensCDRP.exists_nat_subset_Icc_succ hcomp
  let μ := ν.1.restrict (Set.Icc (-(k + 1 : ℝ)) (k + 1))
  have : IsFiniteMeasureOnCompacts ν.1 := ν.2
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr isCompact_Icc.measure_lt_top.ne
  let F : ℝ → Fin J → ℝ := fun x j => φ.1 j x
  have hF : Continuous F := continuous_pi fun j => (φ.1 j).continuous
  have hFi : Integrable F μ := Integrable.of_eval fun j =>
    (testIntegral ν (φ.1 j)).2.1.restrict
  -- Reuse the simultaneous finite-measure approximation theorem.
  obtain ⟨p, _, hp⟩ := GreensCDRP.exists_rationalAtomicMeasure_approx μ F hF hFi hε
  refine ⟨p, fun j => ?_⟩
  have heq : ∫ x, φ.1 j x ∂μ = ∫ x, φ.1 j x ∂ν.1 :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx =>
      image_eq_zero_of_notMem_tsupport fun hs => hx (hk (Set.mem_iUnion.mpr ⟨j, hs⟩))
  have h := hp j
  change |(∫ x, φ.1 j x ∂μ) - ∫ x, φ.1 j x ∂GreensCDRP.rationalAtomicMeasure p| < ε at h
  rw [heq] at h
  exact h


/-- Rational atomic data approximate all test coordinates simultaneously along
a diagonal sequence, for separability in `sec:quotient` and `lem:subspace`. -/
theorem exists_rationalAtomicRadon_sequence (φ : QuotientTestFamily) (ν : PositiveRadonMeasure) :
    ∃ p : ℕ → GreensCDRP.RationalAtomicData, ∀ j,
      Tendsto (fun n => (testIntegral (rationalAtomicRadon (p n)) (φ.1 j)).1)
        atTop (𝓝 (testIntegral ν (φ.1 j)).1) := by
  choose p hp using fun n : ℕ => exists_rationalAtomicRadon_approx φ ν n
    (1 / ((n : ℝ) + 1)) (by positivity)
  refine ⟨p, fun j => ?_⟩
  -- Eventually the j-th coordinate is among the first n approximated coordinates.
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (gt_mem_nhds hε))
  refine ⟨max N (j + 1), fun n hn => ?_⟩
  have hj : j < n := lt_of_lt_of_le (Nat.lt_succ_self j) ((le_max_right N (j + 1)).trans hn)
  rw [Real.dist_eq, abs_sub_comm]
  exact (hp n ⟨j, hj⟩).trans (hN n ((le_max_left N (j + 1)).trans hn))

/-- Compatibility name for the complete metric interface in `sec:quotient`. -/
abbrev CompleteMetricFor := PathLaws.CompleteSeparableMetricFor

/-- The capped coordinate distance of `sec:quotient`, starting at index one. -/
noncomputable abbrev dPositiveRadon (φ : QuotientTestFamily) (μ ν : PositiveRadonMeasure) : ℝ :=
  AppendixD.dPositiveRadon φ μ ν

private theorem distance_series (φ : QuotientTestFamily) (μ ν : PositiveRadonMeasure) :
    dPositiveRadon φ μ ν = ∑' j : ℕ, (2 : ℝ) ^ (-(j + 1 : ℤ)) *
      min 1 (|(testIntegral μ (φ.1 j)).1 - (testIntegral ν (φ.1 j)).1|) := by
  simp only [dPositiveRadon, AppendixD.dPositiveRadon, min_comm]

/-- Each coordinate is controlled by the metric series, for `sec:quotient`. -/
theorem radon_coordinate_le (φ : QuotientTestFamily) (μ ν : PositiveRadonMeasure) (j : ℕ) :
    (2 : ℝ) ^ (-(j + 1 : ℤ)) *
      min 1 (|(testIntegral μ (φ.1 j)).1 - (testIntegral ν (φ.1 j)).1|) ≤
      dPositiveRadon φ μ ν := by
  rw [distance_series]
  exact GreensCDRP.term_le_tsum_two_zpow_mul_min_one
    (t := fun i => |(testIntegral μ (φ.1 i)).1 - (testIntegral ν (φ.1 i)).1|)
    (fun _ => abs_nonneg _) j

/-- Vanishing distance forces equality of Radon measures, for `sec:quotient`. -/
theorem eq_of_dPositiveRadon_eq_zero (φ : QuotientTestFamily) (μ ν : PositiveRadonMeasure)
    (h : dPositiveRadon φ μ ν = 0) : μ = ν := by
  apply φ.measure_eq μ ν
  intro j
  have ht := radon_coordinate_le φ μ ν j
  rw [h] at ht
  have hz : min 1 (|(testIntegral μ (φ.1 j)).1 - (testIntegral ν (φ.1 j)).1|) ≤ 0 :=
    nonpos_of_mul_nonpos_right ht (GreensCDRP.two_zpow_neg_succ_pos j)
  have ha : |(testIntegral μ (φ.1 j)).1 - (testIntegral ν (φ.1 j)).1| = 0 := by
    rcases le_total 1 (|(testIntegral μ (φ.1 j)).1 - (testIntegral ν (φ.1 j)).1|) with hh | hh
    · rw [min_eq_left hh] at hz
      linarith
    · rw [min_eq_right hh] at hz
      exact le_antisymm hz (abs_nonneg _)
  exact sub_eq_zero.mp (abs_eq_zero.mp ha)

/-- The coordinate series gives a metric structure, for `sec:quotient`. -/
theorem exists_radon_metric (φ : QuotientTestFamily) :
    ∃ M : MetricSpace PositiveRadonMeasure, ∀ μ ν, @dist _ M.toDist μ ν = dPositiveRadon φ μ ν := by
  apply GreensCDRP.exists_metricSpace_of_dist
  · intro μ
    simp only [dPositiveRadon, AppendixD.dPositiveRadon, sub_self, abs_zero, min_eq_left zero_le_one, mul_zero, tsum_zero]
  · intro μ ν
    simp only [dPositiveRadon, AppendixD.dPositiveRadon, abs_sub_comm]
  · intro μ ν η
    simp only [distance_series]
    exact GreensCDRP.tsum_two_zpow_mul_min_one_triangle
      (fun _ => abs_nonneg _) (fun _ => abs_nonneg _) (fun _ => abs_nonneg _)
      (fun j => abs_sub_le _ _ _)
  · exact eq_of_dPositiveRadon_eq_zero φ

/-- Distance convergence implies coordinate convergence, for `sec:quotient`. -/
theorem radon_coordinate_tendsto (φ : QuotientTestFamily) (μ : ℕ → PositiveRadonMeasure) (ν : PositiveRadonMeasure)
    (hd : Tendsto (fun n => dPositiveRadon φ (μ n) ν) atTop (𝓝 0)) (j : ℕ) :
    Tendsto (fun n => (testIntegral (μ n) (φ.1 j)).1) atTop
      (𝓝 (testIntegral ν (φ.1 j)).1) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  simp only [Real.dist_eq]
  exact GreensCDRP.tendsto_zero_of_mul_min_one_le
    (GreensCDRP.two_zpow_neg_succ_pos j) (fun _ => abs_nonneg _) hd
    (fun n => radon_coordinate_le φ (μ n) ν j)

/-- Coordinate convergence implies distance convergence, for `sec:quotient`. -/
theorem tendsto_dPositiveRadon (φ : QuotientTestFamily) (μ : ℕ → PositiveRadonMeasure) (ν : PositiveRadonMeasure)
    (hc : ∀ j, Tendsto (fun n => (testIntegral (μ n) (φ.1 j)).1) atTop
      (𝓝 (testIntegral ν (φ.1 j)).1)) :
    Tendsto (fun n => dPositiveRadon φ (μ n) ν) atTop (𝓝 0) := by
  simp only [distance_series]
  apply GreensCDRP.tendsto_tsum_two_zpow_mul_min_one (fun _ _ => abs_nonneg _)
  intro j
  simpa only [sub_self, abs_zero] using ((hc j).sub (tendsto_const_nhds (x := (testIntegral ν (φ.1 j)).1))).abs

/-- The rational atomic measures form a countable dense family for the coordinate
metric, for `sec:quotient`. -/
theorem radon_metric_separable (φ : QuotientTestFamily) (M : MetricSpace PositiveRadonMeasure)
    (hM : ∀ μ ν, @dist _ M.toDist μ ν = dPositiveRadon φ μ ν) :
    @SeparableSpace PositiveRadonMeasure M.toUniformSpace.toTopologicalSpace := by
  have hd : DenseRange rationalAtomicRadon := by
    intro ν
    obtain ⟨p, hc⟩ := exists_rationalAtomicRadon_sequence φ ν
    have hv : Tendsto (fun n => rationalAtomicRadon (p n)) atTop (𝓝 ν) := by
      apply tendsto_iff_dist_tendsto_zero.mpr
      simp only [hM]
      exact tendsto_dPositiveRadon φ _ ν hc
    exact isClosed_closure.mem_of_tendsto hv
      (Eventually.of_forall fun n => subset_closure (Set.mem_range_self (p n)))
  exact SeparableSpace.of_denseRange rationalAtomicRadon hd

@[instance_reducible]
private noncomputable def coordinateTopology (φ : QuotientTestFamily) : TopologicalSpace PositiveRadonMeasure :=
  TopologicalSpace.induced
    (fun ν : PositiveRadonMeasure => fun j : ℕ => (testIntegral ν (φ.1 j)).1) inferInstance

private theorem continuous_coordinate (φ : QuotientTestFamily) (j : ℕ) :
    Continuous[coordinateTopology φ, _] (fun ν : PositiveRadonMeasure => (testIntegral ν (φ.1 j)).1) := by
  let : TopologicalSpace PositiveRadonMeasure := coordinateTopology φ
  exact (continuous_apply j (A := fun _ : ℕ => ℝ)).comp
    (continuous_induced_dom (f := fun ν : PositiveRadonMeasure => fun i : ℕ => (testIntegral ν (φ.1 i)).1))

private theorem metric_topology_eq_coordinate (φ : QuotientTestFamily) (M : MetricSpace PositiveRadonMeasure)
    (hM : ∀ μ ν, @dist _ M.toDist μ ν = dPositiveRadon φ μ ν) :
    M.toUniformSpace.toTopologicalSpace = coordinateTopology φ := by
  apply le_antisymm
  · unfold coordinateTopology
    rw [← continuous_iff_le_induced]
    apply continuous_pi
    intro j
    apply GreensCDRP.continuous_of_tendsto_dist M
    intro μ ν hd
    exact radon_coordinate_tendsto φ μ ν (by simpa only [hM] using hd) j
  · apply GreensCDRP.le_topology_of_continuous_dist M
    intro μ
    let : TopologicalSpace PositiveRadonMeasure := coordinateTopology φ
    simp only [hM, distance_series]
    exact GreensCDRP.continuous_tsum_two_zpow_mul_min_one
      (fun j => (continuous_const.sub (continuous_coordinate φ j)).abs)
      (fun _ _ => abs_nonneg _)

private theorem metric_topology_eq_vague (φ : QuotientTestFamily) (M : MetricSpace PositiveRadonMeasure)
    (hM : ∀ μ ν, @dist _ M.toDist μ ν = dPositiveRadon φ μ ν) :
    M.toUniformSpace.toTopologicalSpace = vagueTopology := by
  apply le_antisymm
  · apply le_iInf
    intro ψ
    rw [← continuous_iff_le_induced]
    apply GreensCDRP.continuous_of_tendsto_dist M
    intro μ ν hd
    apply φ.tendsto_integral
    intro j
    exact radon_coordinate_tendsto φ μ ν (by simpa only [hM] using hd) j
  · rw [metric_topology_eq_coordinate φ M hM]
    unfold coordinateTopology
    rw [← continuous_iff_le_induced]
    let : TopologicalSpace PositiveRadonMeasure := vagueTopology
    apply continuous_pi
    intro j
    exact continuous_iInf_dom (i := φ.1 j) continuous_induced_dom

/-- The coordinate metric is complete by LF extension and the vague-limit theorem,
for `sec:quotient`. -/
theorem radon_metric_complete (φ : QuotientTestFamily) (M : MetricSpace PositiveRadonMeasure)
    (hM : ∀ μ ν, @dist _ M.toDist μ ν = dPositiveRadon φ μ ν) :
    @CompleteSpace PositiveRadonMeasure M.toUniformSpace := by
  apply GreensCDRP.completeSpace_of_dist M
  intro μ hd
  have hc (j : ℕ) : CauchySeq fun n => (testIntegral (μ n) (φ.1 j)).1 := by
    apply GreensCDRP.cauchySeq_of_mul_min_one_abs_le (GreensCDRP.two_zpow_neg_succ_pos j)
      (D := fun p q => dPositiveRadon φ (μ p) (μ q))
    · simpa only [hM] using hd
    · exact fun p q => radon_coordinate_le φ (μ p) (μ q) j
  obtain ⟨ν, hν⟩ := φ.exists_vague_limit μ hc
  refine ⟨ν, ?_⟩
  simp only [hM]
  exact tendsto_dPositiveRadon φ μ ν (fun j => hν (φ.1 j))

/-- A nonnegative coordinate series capped at one has total at most one,
as used for both distances in `sec:quotient` and `lem:subspace`. -/
theorem capped_coordinate_series_le_one (t : ℕ → ℝ) (ht : ∀ j, 0 ≤ t j) :
    (∑' j : ℕ, (2 : ℝ) ^ (-(j + 1 : ℤ)) * min 1 (t j)) ≤ 1 := by
  have hw : (∑' j : ℕ, (2 : ℝ) ^ (-(j + 1 : ℤ))) = 1 := by
    convert tsum_geometric_two' (1 : ℝ) using 1
    apply tsum_congr
    intro j
    simp only [zpow_neg, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast,
      zpow_one, mul_inv_rev]
    ring
  apply LE.le.trans_eq (b := ∑' j : ℕ, (2 : ℝ) ^ (-(j + 1 : ℤ))) _ hw
  apply Summable.tsum_le_tsum
  · intro j
    exact (mul_le_mul_of_nonneg_left (min_le_left 1 (t j))
      (GreensCDRP.two_zpow_neg_succ_pos j).le).trans_eq (mul_one _)
  · exact GreensCDRP.summable_two_zpow_neg_succ_mul
      (fun j => le_min zero_le_one (ht j)) (fun _ => min_le_left _ _)
  · exact GreensCDRP.summable_two_zpow_neg_succ


/-- The coordinate distance is bounded by one, for `sec:quotient`. -/
theorem dPositiveRadon_le_one (φ : QuotientTestFamily) (μ ν : PositiveRadonMeasure) :
    dPositiveRadon φ μ ν ≤ 1 := by
  rw [distance_series]
  exact capped_coordinate_series_le_one _ (fun _ => abs_nonneg _)

/-- The vague metric is complete and separable, and its Borel sets are generated
by the countable test integrals, for `sec:quotient`. -/
theorem vague_complete_metric (φ : QuotientTestFamily) :
    (∀ ν η, dPositiveRadon φ ν η ≤ 1) ∧
    CompleteMetricFor PositiveRadonMeasure vagueTopology (dPositiveRadon φ) ∧
    @borel PositiveRadonMeasure vagueTopology =
      ⨆ j, MeasurableSpace.comap
        (fun ν : PositiveRadonMeasure => (testIntegral ν (φ.1 j)).1) (borel ℝ) := by
  obtain ⟨M, hM⟩ := exists_radon_metric φ
  have hτ := metric_topology_eq_vague φ M hM
  have hcoord := metric_topology_eq_coordinate φ M hM
  refine ⟨dPositiveRadon_le_one φ,
    ⟨M, hM, hτ, radon_metric_complete φ M hM, radon_metric_separable φ M hM⟩, ?_⟩
  -- Borel sets pull back from the countable product of real coordinates.
  rw [← hτ, hcoord]
  unfold coordinateTopology
  rw [borel_comap, ← BorelSpace.measurable_eq (α := ℕ → ℝ)]
  simp only [MeasurableSpace.pi, MeasurableSpace.comap_iSup,
    MeasurableSpace.comap_comp, Function.comp_def]
  apply iSup_congr
  intro j
  exact congrArg (MeasurableSpace.comap (fun ν : PositiveRadonMeasure => (testIntegral ν (φ.1 j)).1))
    (BorelSpace.measurable_eq (α := ℝ))

end KPZErgodicity.Measure
