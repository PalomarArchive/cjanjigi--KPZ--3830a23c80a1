module

public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.Topology.Instances.NNReal.Lemmas
public import Mathlib.Probability.Moments.Variance
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Analysis.SpecificLimits.Basic

/-! Covariance estimates and late visits along deterministic sampling sets (`syn=>uniq`). -/

@[expose] public section

open MeasureTheory Filter Finset ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory

namespace ErgodicTheory

/-- Splitting covariance pairs at a fixed index distance bounds the variance
of visit counts; Appendix E, `syn=>uniq`. -/
theorem variance_visit_sum_le
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℝ) (hX : ∀ i, MemLp (X i) 2 μ)
    (hdiag : ∀ i, variance (X i) μ ≤ 1)
    (hnear : ∀ i j, i < j → covariance (X i) (X j) μ ≤ 1)
    (ε : ℝ) (hε : 0 ≤ ε) (L : ℕ)
    (hfar : ∀ i j, i + L ≤ j → covariance (X i) (X j) μ ≤ ε)
    (n : ℕ) : variance (fun ω => ∑ i ∈ range n, X i ω) μ ≤
      (2 * L + 1 : ℝ) * n + ε * (n : ℝ) ^ 2 := by
  induction n with
  | zero =>
    simp only [range_zero, sum_empty, Nat.cast_zero, mul_zero, zero_pow two_ne_zero, add_zero]
    change variance (0 : Ω → ℝ) μ ≤ 0
    rw [variance_zero]
  | succ n ih =>
    have hsum : MemLp (fun ω => ∑ i ∈ range n, X i ω) 2 μ :=
      memLp_finsetSum _ (fun i _ => hX i)
    -- At most L pairs in the new covariance row are near; the rest are far.
    have hrow : covariance (fun ω => ∑ i ∈ range n, X i ω) (X n) μ ≤ L + n * ε := by
      rw [covariance_fun_sum_left' (fun i _ => hX i) (hX n),
        ← sum_range_add_sum_Ico _ (Nat.sub_le n L)]
      have hfarSum : ∑ i ∈ range (n - L), covariance (X i) (X n) μ ≤ (n : ℝ) * ε := by
        calc
          _ ≤ ∑ _i ∈ range (n - L), ε := sum_le_sum fun i hi =>
            hfar i n (by have := mem_range.mp hi; omega)
          _ = (n - L : ℕ) * ε := by simp only [sum_const, card_range, nsmul_eq_mul]
          _ ≤ (n : ℝ) * ε := mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le n L) hε
      have hnearSum : ∑ i ∈ Ico (n - L) n, covariance (X i) (X n) μ ≤ (L : ℝ) := by
        calc
          _ ≤ ∑ _i ∈ Ico (n - L) n, (1 : ℝ) := sum_le_sum fun i hi =>
            hnear i n (mem_Ico.mp hi).2
          _ = (n - (n - L) : ℕ) := by simp only [sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
          _ ≤ (L : ℝ) := by exact_mod_cast (show n - (n - L) ≤ L by omega)
      linarith only [hfarSum, hnearSum]
    simp_rw [sum_range_succ]
    rw [variance_fun_add hsum (hX n)]
    push_cast
    nlinarith only [ih, hrow, hdiag n, hε]

/-- Positive means and uniformly decaying covariances force arbitrarily late nonzero
observations; Appendix E, `syn=>uniq`. -/
theorem ae_late_nonzero_of_covariance
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℝ) (hX : ∀ i, MemLp (X i) 2 μ)
    (p : ℝ) (hp : 0 < p) (hmean : ∀ i, ∫ ω, X i ω ∂μ = p)
    (hdiag : ∀ i, variance (X i) μ ≤ 1)
    (hnear : ∀ i j, i < j → covariance (X i) (X j) μ ≤ 1)
    (hfar : ∀ ε : ℝ, 0 < ε → ∃ L : ℕ,
      ∀ i j, i + L ≤ j → covariance (X i) (X j) μ ≤ ε) :
    ∀ᵐ ω ∂μ, ∀ K : ℕ, ∃ i ≥ K, X i ω ≠ 0 := by
  let f : ℕ → Ω → ℝ := fun n ω => (n + 1 : ℝ)⁻¹ * ∑ i ∈ range (n + 1), X i ω
  have hf (n : ℕ) : MemLp (f n) 2 μ :=
    (memLp_finsetSum _ (fun i _ => hX i)).const_mul _
  have hfmean (n : ℕ) : ∫ ω, f n ω ∂μ = p := by
    dsimp only [f]
    rw [integral_const_mul, integral_finsetSum _ (fun i _ => (hX i).integrable one_le_two)]
    simp only [hmean, sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    exact inv_mul_cancel_left₀ (by positivity) p
  have hfvar (n L : ℕ) (ε : ℝ) (hε : 0 ≤ ε)
      (hL : ∀ i j, i + L ≤ j → covariance (X i) (X j) μ ≤ ε) :
      variance (f n) μ ≤ (2 * L + 1 : ℝ) / (n + 1) + ε := by
    rw [show f n = fun ω => (n + 1 : ℝ)⁻¹ * (∑ i ∈ range (n + 1), X i ω) from rfl,
      variance_const_mul]
    calc
      _ ≤ (n + 1 : ℝ)⁻¹ ^ 2 *
          ((2 * L + 1 : ℝ) * (n + 1 : ℕ) + ε * ((n + 1 : ℕ) : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left (variance_visit_sum_le μ X hX hdiag hnear ε hε L hL _)
          (sq_nonneg _)
      _ = (2 * L + 1 : ℝ) / (n + 1) + ε := by push_cast; field_simp
  -- First increase the number of samples for fixed L, then let the far bound vanish.
  have hfvarlim : Tendsto (fun n => variance (f n) μ) atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨L, hL⟩ := hfar (δ / 2) (half_pos hδ)
    have hlim : Tendsto (fun n : ℕ => (2 * L + 1 : ℝ) / (n + 1)) atTop (nhds 0) := by
      simpa only [mul_zero, div_eq_mul_inv, one_mul] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (2 * L + 1 : ℝ)
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds (half_pos hδ)))
    refine ⟨N, fun n hn => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (variance_nonneg _ _)]
    have hv := hfvar n L (δ / 2) (half_pos hδ).le hL
    linarith only [hv, hN n hn]
  -- Chebyshev converts the vanishing variance into convergence in measure.
  have hconv : TendstoInMeasure μ f atTop (fun _ => p) := by
    rw [tendstoInMeasure_iff_dist]
    intro ε hε
    have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal (variance (f n) μ / ε ^ 2))
        atTop (nhds 0) := by
      simpa only [zero_div, ENNReal.ofReal_zero, Function.comp_def] using
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hfvarlim.div_const (ε ^ 2))
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ => bot_le) (fun n => ?_)
    simpa only [Real.dist_eq, hfmean] using meas_ge_le_variance_div_sq (hf n) hε
  -- On the almost surely convergent subsequence, finitely many nonzero terms
  -- would instead give limit zero.
  obtain ⟨ns, hns, hae⟩ := hconv.exists_seq_tendsto_ae
  filter_upwards [hae] with ω hω
  intro K
  by_contra hnone
  have htail : ∀ i, K ≤ i → X i ω = 0 := by
    intro i hi
    by_contra hne
    exact hnone ⟨i, hi, hne⟩
  have hsum (n : ℕ) (hn : K ≤ n) :
      ∑ i ∈ range n, X i ω = ∑ i ∈ range K, X i ω := by
    apply (sum_subset (range_mono hn) ?_).symm
    intro i _ hi
    exact htail i (Nat.le_of_not_lt (fun h => hi (mem_range.mpr h)))
  have hzero : Tendsto (fun n => f (ns n) ω) atTop (nhds 0) := by
    have hh := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
      hns.tendsto_atTop).mul_const (∑ i ∈ range K, X i ω)
    simp only [zero_mul] at hh
    apply hh.congr'
    filter_upwards [hns.tendsto_atTop.eventually (eventually_ge_atTop K)] with n hn
    dsimp only [f]
    rw [hsum (ns n + 1) (hn.trans (Nat.le_succ _))]
    simp only [Function.comp_apply, one_div]
  exact hp.ne' (tendsto_nhds_unique hω hzero)

/-- An unbounded sampling set contains times separated by at least one;
Appendix E, `syn=>uniq`. -/
theorem exists_sampled_times_with_gaps (T : Set ℝ≥0) (hTu : ¬ BddAbove T) :
    ∃ t : ℕ → ℝ≥0, (∀ n, t n ∈ T) ∧
      (∀ n, t n + 1 ≤ t (n + 1)) ∧ (∀ n : ℕ, (n : ℝ≥0) ≤ t n) := by
  classical
  -- Choose each new time beyond the preceding time plus one.
  have hex : ∀ x : ℝ≥0, ∃ y ∈ T, x < y := not_bddAbove_iff.mp hTu
  choose next hmem hnext using hex
  let t : ℕ → ℝ≥0 := fun n => Nat.rec (next 0) (fun _ x => next (x + 1)) n
  have htmem : ∀ n, t n ∈ T := by
    intro n
    cases n with
    | zero => exact hmem 0
    | succ n => exact hmem (t n + 1)
  have htgap : ∀ n, t n + 1 ≤ t (n + 1) :=
    fun n => (hnext (t n + 1)).le
  -- Summing the unit gaps puts the nth time beyond n.
  refine ⟨t, htmem, htgap, ?_⟩
  intro n
  induction n with
  | zero => simpa only [Nat.cast_zero] using (show (0 : ℝ≥0) ≤ t 0 from bot_le)
  | succ n ih =>
    simpa only [Nat.cast_add, Nat.cast_one] using
      (add_le_add ih (le_refl (1 : ℝ≥0))).trans (htgap n)

/-- A pair of backward-time visits has the forward autocorrelation mass;
Appendix E, `syn=>uniq`. -/
theorem measure_backward_visit_pair
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (θ : ℝ → Ω → Ω)
    (hadd : ∀ s t ω, θ (s + t) ω = θ s (θ t ω))
    (hpres : ∀ t, MeasurePreserving (θ t) μ μ)
    (A : Set Ω) (hA : MeasurableSet A) (s t : ℝ) :
    μ (θ (-s) ⁻¹' A ∩ θ (-t) ⁻¹' A) = μ (A ∩ θ (t - s) ⁻¹' A) := by
  -- Translate the pair by t, using measure preservation.
  have hset : θ (-s) ⁻¹' A ∩ θ (-t) ⁻¹' A =
      θ (-t) ⁻¹' (A ∩ θ (t - s) ⁻¹' A) := by
    ext ω
    have hcomp : θ (t - s) (θ (-t) ω) = θ (-s) ω := by
      rw [← hadd]
      congr 1
      ring
    simp only [Set.mem_inter_iff, Set.mem_preimage, hcomp, and_comm]
  rw [hset]
  exact (hpres (-t)).measure_preimage
    (hA.inter ((hpres (t - s)).measurable hA)).nullMeasurableSet

/-- Mixing of a positive-probability event gives arbitrarily late visits along
any unbounded deterministic sampling set; Appendix E, `syn=>uniq`. -/
theorem sampled_visits_of_mixing_event
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (θ : ℝ → Ω → Ω)
    (hzero : ∀ ω, θ 0 ω = ω)
    (hadd : ∀ s t ω, θ (s + t) ω = θ s (θ t ω))
    (hpres : ∀ t, MeasurePreserving (θ t) μ μ)
    (A : Set Ω) (hA : MeasurableSet A) (hpos : 0 < μ A)
    (hmix :
      Tendsto (fun u : ℝ => μ (A ∩ θ u ⁻¹' A))
        atTop (nhds (μ A * μ A)))
    (T : Set ℝ≥0) (hTu : ¬ BddAbove T) :
    ∀ᵐ ω ∂μ, ∀ N : ℕ,
      ∃ t ∈ T, (N : ℝ≥0) ≤ t ∧ θ (-(t : ℝ)) ω ∈ A := by
  classical
  let p : ℝ := μ.real A
  have hp : 0 < p := ENNReal.toReal_pos hpos.ne' (measure_ne_top μ A)
  -- Use a unit-separated sequence chosen independently of the mixing thresholds.
  have hmixreal : Tendsto (fun u : ℝ => (μ (A ∩ θ u ⁻¹' A)).toReal)
      atTop (nhds (p * p)) := by
    simpa only [ENNReal.toReal_mul, p, measureReal_def, Function.comp_def] using
      (ENNReal.tendsto_toReal (ENNReal.mul_ne_top (measure_ne_top μ A)
        (measure_ne_top μ A))).comp hmix
  obtain ⟨t, htmem, htunit, htnat⟩ := exists_sampled_times_with_gaps T hTu
  have htunitReal (n : ℕ) : (t n : ℝ) + 1 ≤ (t (n + 1) : ℝ) := by
    exact_mod_cast htunit n
  have hshift : Monotone (fun n : ℕ => (t n : ℝ) - (n : ℝ)) := by
    apply monotone_nat_of_le_succ
    intro n
    have h := htunitReal n
    push_cast
    linarith only [h]
  have htsep (i j : ℕ) (hij : i ≤ j) :
      (j : ℝ) - i ≤ (t j : ℝ) - t i := by
    have h := hshift hij
    linarith only [h]
  let E : ℕ → Set Ω := fun i => θ (-(t i : ℝ)) ⁻¹' A
  let X : ℕ → Ω → ℝ := fun i => (E i).indicator 1
  have hE (i : ℕ) : MeasurableSet (E i) := (hpres _).measurable hA
  have hX (i : ℕ) : MemLp (X i) 2 μ := (memLp_const (1 : ℝ)).indicator (hE i)
  have hmean (i : ℕ) : ∫ ω, X i ω ∂μ = p := by
    rw [show X i = (E i).indicator 1 from rfl, integral_indicator_one (hE i)]
    exact (hpres _).measureReal_preimage hA.nullMeasurableSet
  -- Identify the covariance with the centered autocorrelation from mixing.
  have hcov (i j : ℕ) : ProbabilityTheory.covariance (X i) (X j) μ =
      (μ (A ∩ θ ((t j : ℝ) - t i) ⁻¹' A)).toReal - p * p := by
    rw [ProbabilityTheory.covariance_eq_sub (hX i) (hX j), hmean, hmean]
    have hprod : X i * X j = (E i ∩ E j).indicator 1 :=
      (Set.inter_indicator_one).symm
    rw [hprod, integral_indicator_one ((hE i).inter (hE j))]
    exact congrArg (fun q : ℝ≥0∞ => q.toReal - p * p)
      (measure_backward_visit_pair μ θ hadd hpres A hA _ _)
  have hdiag (i : ℕ) : ProbabilityTheory.variance (X i) μ ≤ 1 := by
    rw [← ProbabilityTheory.covariance_self (hX i).aemeasurable,
      hcov, sub_self, show θ 0 = id from funext hzero, Set.preimage_id, Set.inter_self]
    change p - p * p ≤ 1
    have hple : p ≤ 1 := measureReal_le_one
    nlinarith only [hple, sq_nonneg p]
  have hnear (i j : ℕ) (_hij : i < j) :
      ProbabilityTheory.covariance (X i) (X j) μ ≤ 1 := by
    rw [hcov]
    have hprob : (μ (A ∩ θ ((t j : ℝ) - t i) ⁻¹' A)).toReal ≤ 1 := measureReal_le_one
    nlinarith only [hprob, sq_nonneg p]
  -- For a fixed mixing tolerance, all pairs separated by L indices are far.
  have hfar (ε : ℝ) (hε : 0 < ε) : ∃ L : ℕ, ∀ i j,
      i + L ≤ j → ProbabilityTheory.covariance (X i) (X j) μ ≤ ε := by
    obtain ⟨r, hr⟩ := Metric.tendsto_atTop.mp hmixreal ε hε
    obtain ⟨L, hL⟩ := exists_nat_ge r
    refine ⟨L, fun i j hij => ?_⟩
    have hindex : (i : ℝ) + L ≤ j := by exact_mod_cast hij
    have hsep := htsep i j (by omega)
    have htime : r ≤ (t j : ℝ) - t i := by linarith only [hL, hindex, hsep]
    rw [hcov]
    exact (le_abs_self _).trans (hr _ htime).le
  -- The variance bound, Chebyshev, and an almost surely convergent subsequence
  -- exclude finitely many visits.
  have hae := ae_late_nonzero_of_covariance μ X hX p hp hmean hdiag hnear hfar
  filter_upwards [hae] with ω hω
  intro N
  obtain ⟨i, hi, hvisit⟩ := hω N
  refine ⟨t i, htmem i, (by exact_mod_cast hi : (N : ℝ≥0) ≤ i) |>.trans (htnat i), ?_⟩
  by_contra hnot
  apply hvisit
  exact Set.indicator_of_notMem (show ω ∉ E i from hnot) _

end ErgodicTheory
