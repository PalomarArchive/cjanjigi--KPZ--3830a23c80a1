module

public import GreensCDRP.Topology.ICM.Distance
public import Mathlib.MeasureTheory.Integral.IntegrableOn
import GreensCDRP.Topology.ICM.Basic
import GreensCDRP.MeasureTheory.GaussianWeight
import Mathlib

/-!
# Rational atomic approximation in ICM

The separability argument of `lem:ICM` first truncates the measure, then approximates
finitely many continuous tests by finite measures with rational masses and positions.
Zero coefficients are allowed in the encoding and may be discarded; the empty sum is zero.
-/

@[expose] public section

namespace GreensCDRP

open MeasureTheory Filter Topology
open scoped ENNReal

/-- `lem:ICM`: finite rational masses at rational positions, including the empty sum. -/
abbrev RationalAtomicData := Σ n : ℕ, (Fin n → ℚ≥0) × (Fin n → ℚ)

/-- `lem:ICM`: the measure encoded by rational masses and positions. -/
noncomputable def rationalAtomicMeasure (p : RationalAtomicData) : Measure ℝ :=
  ∑ i, ENNReal.ofReal (p.2.1 i : ℝ) • Measure.dirac (p.2.2 i : ℝ)

/-- `lem:ICM`: finite rational atomic measures integrate every real-valued function. -/
theorem integrable_rationalAtomicMeasure (p : RationalAtomicData) (f : ℝ → ℝ) :
    Integrable f (rationalAtomicMeasure p) := by
  apply integrable_finsetSum_measure.2
  intro i _
  exact (integrable_dirac (by finiteness)).smul_measure ENNReal.ofReal_ne_top

/-- `lem:ICM`: integration against a rational atomic measure is a finite weighted sum. -/
theorem integral_rationalAtomicMeasure (p : RationalAtomicData) (f : ℝ → ℝ) :
    Integrable f (rationalAtomicMeasure p) ∧
      ∫ x, f x ∂rationalAtomicMeasure p = ∑ i, (p.2.1 i : ℝ) * f (p.2.2 i : ℝ) := by
  refine ⟨integrable_rationalAtomicMeasure p f, ?_⟩
  rw [rationalAtomicMeasure, integral_finsetSum_measure]
  · simp only [integral_smul_measure, integral_dirac, smul_eq_mul]
    simp only [ENNReal.toReal_ofReal (NNRat.cast_nonneg _)]
  · intro i _
    exact (integrable_dirac (by finiteness)).smul_measure ENNReal.ofReal_ne_top

/-- `lem:ICM`: rational atomic measures, including zero, are admissible. -/
theorem rationalAtomicMeasure_mem (p : RationalAtomicData) :
    rationalAtomicMeasure p ∈ icm ∪ {0} := by
  apply mem_icm_union_zero_of_lintegral
  intro m
  exact (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => (Real.exp_pos _).le)).1
    (integrable_rationalAtomicMeasure p _).2

/-- `lem:ICM`: the rational atomic family viewed in the unchanged ICM carrier. -/
noncomputable def rationalAtomicICM (p : RationalAtomicData) : ↥(icm ∪ {0}) :=
  ⟨rationalAtomicMeasure p, rationalAtomicMeasure_mem p⟩

/-- `lem:ICM`: the empty rational atomic sum is the zero measure. -/
theorem rationalAtomicMeasure_zero :
    rationalAtomicMeasure ⟨0, (Fin.elim0, Fin.elim0)⟩ = 0 := by
  simp [rationalAtomicMeasure]

private theorem rational_sum_mem_closure {ι κ : Type*} [Fintype ι] [Fintype κ]
    (F : ℝ → κ → ℝ) (b : ι → ℚ) (c : ι → ℝ) (hc : ∀ i, 0 ≤ c i) :
    (∑ i, c i • F (b i)) ∈ closure
      (Set.range fun p : RationalAtomicData =>
        fun j : κ => ∫ x, F x j ∂rationalAtomicMeasure p) := by
  classical
  let G : (ι → ℝ) → κ → ℝ := fun a => ∑ i, max (a i) 0 • F (b i)
  have hG : Continuous G := by
    exact continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).max continuous_const).smul continuous_const
  have hd : DenseRange (fun a : ι → ℚ => fun i => (a i : ℝ)) :=
    DenseRange.piMap fun _ => Rat.denseRange_cast
  have hmem := mem_closure_image hG.continuousAt (hd c)
  apply closure_mono (s := G '' Set.range (fun a : ι → ℚ => fun i => (a i : ℝ))) ?_ ?_
  · rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
    let e := Fintype.equivFin ι
    let p : RationalAtomicData := ⟨Fintype.card ι,
      ((fun i => ⟨max (a (e.symm i)) 0, le_max_right _ _⟩), b ∘ e.symm)⟩
    refine ⟨p, ?_⟩
    ext j
    change (∫ x, F x j ∂rationalAtomicMeasure p) = _
    rw [(integral_rationalAtomicMeasure p _).2]
    dsimp [G, p]
    rw [← e.sum_comp]
    simp
  · simpa only [G, max_eq_left (hc _)] using hmem

private theorem finite_integrals_mem_closure {κ : Type*} [Fintype κ]
    (μ : Measure ℝ) [IsFiniteMeasure μ] (F : ℝ → κ → ℝ)
    (hF : Continuous F) (hFi : Integrable F μ) :
    (fun j => ∫ x, F x j ∂μ) ∈ closure
      (Set.range fun p : RationalAtomicData =>
        fun j : κ => ∫ x, F x j ∂rationalAtomicMeasure p) := by
  classical
  let s := Set.range (fun q : ℚ => F q)
  have h0 : F 0 ∈ s := ⟨0, by simp⟩
  have hs (x : ℝ) : F x ∈ closure s := by
    simpa only [s, ← Set.image_univ, Set.image_image, Function.comp_def] using
      mem_closure_image hF.continuousAt (Rat.denseRange_cast x)
  let S := SimpleFunc.approxOn F hF.measurable s (F 0) h0
  -- Approximate the finitely many tests simultaneously by simple functions.
  have hlim := tendsto_integral_approxOn_of_measurable hFi hF.measurable
    (ae_of_all _ hs) h0 (integrable_const (F 0))
  have hS (n : ℕ) : (S n).integral μ ∈ closure
      (Set.range fun p : RationalAtomicData =>
        fun j : κ => ∫ x, F x j ∂rationalAtomicMeasure p) := by
    have hb : ∀ y : (S n).range, ∃ q : ℚ, F q = y.1 := by
      intro y
      obtain ⟨x, hx⟩ := (S n).mem_range.1 y.2
      rw [← hx]
      exact SimpleFunc.approxOn_mem hF.measurable h0 n x
    choose b hb using hb
    -- The masses of the simple-function cells are approximated by rational masses.
    have hsum := rational_sum_mem_closure F b
      (fun y : (S n).range => μ.real ((S n) ⁻¹' {y.1})) (fun _ => ENNReal.toReal_nonneg)
    simp_rw [hb] at hsum
    rw [Finset.sum_coe_sort (S n).range
      (fun y => μ.real ((S n) ⁻¹' {y}) • y)] at hsum
    simpa only [SimpleFunc.integral_eq] using hsum
  have hmem := isClosed_closure.mem_of_tendsto hlim (Eventually.of_forall hS)
  convert hmem using 1
  ext j
  exact (eval_integral (fun j => hFi.eval j) j).symm

/-- `lem:ICM`: finitely many continuous, integrable tests of a finite measure can be
approximated simultaneously by rational masses at rational positions. -/
theorem exists_rationalAtomicMeasure_approx {κ : Type*} [Fintype κ]
    (μ : Measure ℝ) [IsFiniteMeasure μ] (F : ℝ → κ → ℝ)
    (hF : Continuous F) (hFi : Integrable F μ) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : RationalAtomicData, Integrable F (rationalAtomicMeasure p) ∧ ∀ j,
      |(∫ x, F x j ∂μ) - ∫ x, F x j ∂rationalAtomicMeasure p| < ε := by
  obtain ⟨_, ⟨p, rfl⟩, hp⟩ := Metric.mem_closure_iff.1
    (finite_integrals_mem_closure μ F hF hFi) ε hε
  refine ⟨p, Integrable.of_eval (fun j => integrable_rationalAtomicMeasure p (fun x => F x j)),
    fun j => ?_⟩
  simpa only [Real.dist_eq] using lt_of_le_of_lt (dist_le_pi_dist _ _ j) hp

/-- `lem:ICM`: one compact interval contains the selected test supports and leaves
arbitrarily small tails for all selected Gaussian weights. -/
theorem exists_icm_truncation (φ : {φ : ℕ → ℝ → ℝ // IsICMTestFamily φ})
    (ζ : ↥(icm ∪ {0})) (J M : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℕ, (∀ j : Fin J, tsupport (φ.1 j) ⊆ Set.Icc (-(K : ℝ)) K) ∧
      ∀ m : Fin M,
        IntegrableOn (fun y => Real.exp (-((1 / (m.1 + 1 : ℝ)) * y ^ 2)))
          (Set.Icc (-(K : ℝ)) K)ᶜ ζ.1 ∧
        ∫ y in (Set.Icc (-(K : ℝ)) K)ᶜ,
          Real.exp (-((1 / (m.1 + 1 : ℝ)) * y ^ 2)) ∂ζ.1 < ε := by
  have hcomp : IsCompact (⋃ j : Fin J, tsupport (φ.1 j)) :=
    isCompact_iUnion fun j => (φ.2.1 j).2.2.isCompact
  obtain ⟨k, hk⟩ := exists_nat_subset_Icc_succ hcomp
  -- Gaussian integrability makes the two-sided tails tend to zero.
  have ht (m : Fin M) : Tendsto (fun K : ℕ =>
      ∫ y in (Set.Icc (-(K : ℝ)) K)ᶜ,
        Real.exp (-((1 / (m.1 + 1 : ℝ)) * y ^ 2)) ∂ζ.1) atTop (𝓝 0) := by
    have hi := integrable_exp_of_mem_icm_union_zero ζ.2
      (show (0 : ℝ) < 1 / (m.1 + 1 : ℝ) by positivity)
    have hlim : Tendsto (fun K : ℕ => ∫ y in Set.Icc (-(K : ℝ)) K,
        Real.exp (-((1 / (m.1 + 1 : ℝ)) * y ^ 2)) ∂ζ.1) atTop
        (𝓝 (∫ y, Real.exp (-((1 / (m.1 + 1 : ℝ)) * y ^ 2)) ∂ζ.1)) :=
      (aecover_Icc (μ := ζ.1)
        (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
        tendsto_natCast_atTop_atTop).integral_tendsto_of_countably_generated hi
    have hz :=
      (tendsto_const_nhds (x := ∫ y, Real.exp (-((1 / (m.1 + 1 : ℝ)) * y ^ 2)) ∂ζ.1)).sub hlim
    rw [sub_self] at hz
    simpa only [setIntegral_compl measurableSet_Icc hi] using hz
  have he : ∀ᶠ K : ℕ in atTop, ∀ m : Fin M,
      ∫ y in (Set.Icc (-(K : ℝ)) K)ᶜ,
        Real.exp (-((1 / (m.1 + 1 : ℝ)) * y ^ 2)) ∂ζ.1 < ε :=
    eventually_all.2 fun m => (ht m).eventually (gt_mem_nhds hε)
  obtain ⟨K, hK, htail⟩ := ((eventually_ge_atTop (k + 1)).and he).exists
  refine ⟨K, fun j x hx => ?_, fun m => ⟨?_, htail m⟩⟩
  · have hxk := hk (Set.mem_iUnion.2 ⟨j, hx⟩)
    have hcast : (k + 1 : ℝ) ≤ K := by exact_mod_cast hK
    exact ⟨(neg_le_neg hcast).trans hxk.1, hxk.2.trans hcast⟩
  · exact (integrable_exp_of_mem_icm_union_zero ζ.2
      (show (0 : ℝ) < 1 / (m.1 + 1 : ℝ) by positivity)).integrableOn

/-- `lem:ICM`: rational atomic measures approximate any finite selection of the
supplied admissible tests and the Gaussian coordinates in `eq:ICMm`. -/
theorem exists_rationalAtomicICM_approx
    (φ : {φ : ℕ → ℝ → ℝ // IsICMTestFamily φ})
    (ζ : ↥(icm ∪ {0})) (J M : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : RationalAtomicData,
      (∀ j : Fin J, Integrable (φ.1 j) ζ.1 ∧
        Integrable (φ.1 j) (rationalAtomicICM p).1 ∧
        |(∫ x, φ.1 j x ∂ζ.1) - ∫ x, φ.1 j x ∂(rationalAtomicICM p).1| < ε) ∧
      ∀ m : Fin M,
        Integrable (fun y => Real.exp (-((1 / (m.1 + 1 : ℝ)) * y ^ 2))) ζ.1 ∧
        Integrable (fun y => Real.exp (-((1 / (m.1 + 1 : ℝ)) * y ^ 2)))
          (rationalAtomicICM p).1 ∧
        |(∫ y, Real.exp (-((1 / (m.1 + 1 : ℝ)) * y ^ 2)) ∂ζ.1) -
          ∫ y, Real.exp (-((1 / (m.1 + 1 : ℝ)) * y ^ 2))
            ∂(rationalAtomicICM p).1| < ε := by
  obtain ⟨K, hsupport, htail⟩ := exists_icm_truncation φ ζ J M (half_pos hε)
  let μ := ζ.1.restrict (Set.Icc (-(K : ℝ)) K)
  have : IsFiniteMeasureOnCompacts ζ.1 := isFiniteMeasureOnCompacts_of_mem_icm_union_zero ζ.2
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 isCompact_Icc.measure_lt_top.ne
  let F : ℝ → (Fin J ⊕ Fin M) → ℝ := fun x i =>
    match i with
    | Sum.inl j => φ.1 j x
    | Sum.inr m => Real.exp (-((1 / (m.1 + 1 : ℝ)) * x ^ 2))
  -- On the finite restriction, approximate the compact tests and weights together.
  have hF : Continuous F := continuous_pi fun i => by
    cases i with
    | inl j => exact (φ.2.1 j).1
    | inr m => dsimp [F]; fun_prop
  have hFi : Integrable F μ := Integrable.of_eval fun i => by
    cases i with
    | inl j =>
      exact (integrable_of_mem_icm_union_zero ζ.2 (φ.2.1 j).1 (φ.2.1 j).2.2).restrict
    | inr m =>
      exact (integrable_exp_of_mem_icm_union_zero ζ.2
        (show (0 : ℝ) < 1 / (m.1 + 1 : ℝ) by positivity)).restrict
  obtain ⟨p, _, hp⟩ := exists_rationalAtomicMeasure_approx μ F hF hFi (half_pos hε)
  refine ⟨p, ?_, ?_⟩
  · intro j
    refine ⟨integrable_of_mem_icm_union_zero ζ.2 (φ.2.1 j).1 (φ.2.1 j).2.2,
      integrable_rationalAtomicMeasure p _, ?_⟩
    have htest : ∫ x, φ.1 j x ∂μ = ∫ x, φ.1 j x ∂ζ.1 :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx =>
        image_eq_zero_of_notMem_tsupport fun hs => hx (hsupport j hs)
    have hj := hp (Sum.inl j)
    change |(∫ x, φ.1 j x ∂μ) - ∫ x, φ.1 j x ∂rationalAtomicMeasure p| < ε / 2 at hj
    rw [htest] at hj
    exact hj.trans (by linarith)
  · intro m
    have hi := integrable_exp_of_mem_icm_union_zero ζ.2
      (show (0 : ℝ) < 1 / (m.1 + 1 : ℝ) by positivity)
    refine ⟨hi, integrable_rationalAtomicMeasure p _, ?_⟩
    change |(∫ y, Real.exp (-((1 / (m.1 + 1 : ℝ)) * y ^ 2)) ∂ζ.1) -
      ∫ y, Real.exp (-((1 / (m.1 + 1 : ℝ)) * y ^ 2)) ∂rationalAtomicMeasure p| < ε
    have hsplit := integral_add_compl (s := Set.Icc (-(K : ℝ)) K) measurableSet_Icc hi
    have hpos : 0 ≤ ∫ y in (Set.Icc (-(K : ℝ)) K)ᶜ,
        Real.exp (-((1 / (m.1 + 1 : ℝ)) * y ^ 2)) ∂ζ.1 :=
      integral_nonneg fun _ => (Real.exp_pos _).le
    have herror : |(∫ y, Real.exp (-((1 / (m.1 + 1 : ℝ)) * y ^ 2)) ∂ζ.1) -
        ∫ y, Real.exp (-((1 / (m.1 + 1 : ℝ)) * y ^ 2)) ∂μ| < ε / 2 := by
      rw [← hsplit, add_sub_cancel_left, abs_of_nonneg hpos]
      exact (htail m).2
    have hm := hp (Sum.inr m)
    change |(∫ y, Real.exp (-((1 / (m.1 + 1 : ℝ)) * y ^ 2)) ∂μ) -
      ∫ y, Real.exp (-((1 / (m.1 + 1 : ℝ)) * y ^ 2)) ∂rationalAtomicMeasure p| < ε / 2 at hm
    exact (abs_sub_le _ (∫ y, Real.exp (-((1 / (m.1 + 1 : ℝ)) * y ^ 2)) ∂μ) _).trans_lt
      (by linarith)

/-- `lem:ICM`: the family of rational atomic measures is countable. -/
theorem countable_range_rationalAtomicICM : (Set.range rationalAtomicICM).Countable :=
  Set.countable_range _

private theorem tendsto_of_initial_segment_approx (u : ℕ → ℕ → ℝ) (L : ℕ → ℝ)
    (h : ∀ n, ∀ j : Fin n, |L j - u n j| < 1 / (n + 1 : ℝ)) (j : ℕ) :
    Tendsto (fun n => u n j) atTop (𝓝 (L j)) := by
  apply tendsto_iff_dist_tendsto_zero.2
  have he : ∀ᶠ n : ℕ in atTop, dist (u n j) (L j) ≤ 1 / (n + 1 : ℝ) := by
    filter_upwards [eventually_gt_atTop j] with n hn
    simpa only [Real.dist_eq, abs_sub_comm] using (h n ⟨j, hn⟩).le
  exact squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) he
    tendsto_one_div_add_atTop_nhds_zero_nat

/-- `lem:ICM`: rational atomic measures are dense for the distance `eq:ICMm`, for
the same supplied admissible family and any metric realizing that distance. -/
theorem denseRange_rationalAtomicICM
    (φ : {φ : ℕ → ℝ → ℝ // IsICMTestFamily φ}) (M : MetricSpace ↥(icm ∪ {0}))
    (hM : ∀ ζ η, @dist _ M.toDist ζ η = icmDistanceFamily φ ζ η) :
    @DenseRange ↥(icm ∪ {0}) M.toUniformSpace.toTopologicalSpace
      RationalAtomicData rationalAtomicICM := by
  classical
  let _ := M
  intro ζ
  -- Increasing finite selections give a single sequence converging in every coordinate.
  choose p hpC hpG using fun n : ℕ =>
    exists_rationalAtomicICM_approx φ ζ n n
      (show (0 : ℝ) < 1 / (n + 1 : ℝ) by positivity)
  have hC := tendsto_of_initial_segment_approx
    (fun n j => ∫ x, φ.1 j x ∂(rationalAtomicICM (p n)).1)
    (fun j => ∫ x, φ.1 j x ∂ζ.1) (fun n j => (hpC n j).2.2)
  have hG := tendsto_of_initial_segment_approx
    (fun n m => ∫ y, Real.exp (-((1 / (m + 1 : ℝ)) * y ^ 2))
      ∂(rationalAtomicICM (p n)).1)
    (fun m => ∫ y, Real.exp (-((1 / (m + 1 : ℝ)) * y ^ 2)) ∂ζ.1)
    (fun n m => (hpG n m).2.2)
  -- The capped summable series turns coordinate convergence into metric convergence.
  have hd := tendsto_icmDistanceFamily_of_coord φ hC hG
  have ht : Tendsto (fun n => rationalAtomicICM (p n)) atTop (𝓝 ζ) :=
    tendsto_iff_dist_tendsto_zero.2 (by simpa only [hM] using hd)
  exact mem_closure_of_tendsto ht (Eventually.of_forall fun n => Set.mem_range_self (p n))

end GreensCDRP

end
