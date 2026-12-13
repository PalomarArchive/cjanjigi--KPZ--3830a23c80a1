module

public import GaussianAnalysis.MultipleIntegral.TimeCellProducts
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Wick products, factorial tails and time truncation

Shared finite-product limits, orthogonal remainders and L² continuity
for the chronological expansion in [BI-6.1].
-/

@[expose] public section

namespace GaussianAnalysis

open MeasureTheory Filter
open scoped ENNReal Topology

private theorem log_one_add_error_bound {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ x - Real.log (1 + x) ∧ x - Real.log (1 + x) ≤ x ^ 2 := by
  have hp : 0 < 1 + x := by positivity
  have hu := Real.log_le_sub_one_of_pos hp
  have hl := Real.one_sub_inv_le_log_of_pos hp
  constructor
  · linarith only [hu]
  · have he : x - (1 - (1 + x)⁻¹) = x ^ 2 / (1 + x) := by
      field_simp; ring
    calc
      x - Real.log (1 + x) ≤ x - (1 - (1 + x)⁻¹) := sub_le_sub_left hl _
      _ = x ^ 2 / (1 + x) := he
      _ ≤ x ^ 2 := div_le_self (sq_nonneg x) (by linarith only [hx])

/-- Fixed total variance and vanishing maximal cell variance give the
exponential limit of the variance product in [BI-6.1]. -/
theorem variance_product_tendsto_exp (c : ℝ) (hc : 0 ≤ c)
    (m : ℕ → ℕ) (a : (r : ℕ) → Fin (m r) → ℝ)
    (ha : ∀ r i, 0 ≤ a r i) (hsum : ∀ r, ∑ i, a r i = c)
    (hsmall : ∀ η : ℝ, 0 < η → ∀ᶠ r in atTop, ∀ i, a r i < η) :
    Tendsto (fun r => ∏ i, (1 + a r i)) atTop (𝓝 (Real.exp c)) := by
  -- The logarithm loses at most the sum of squared cell variances.
  have herr (r : ℕ) : 0 ≤ c - ∑ i, Real.log (1 + a r i) := by
    rw [← hsum r, ← Finset.sum_sub_distrib]
    exact Finset.sum_nonneg fun i _ => (log_one_add_error_bound (ha r i)).1
  have hlog : Tendsto (fun r => ∑ i, Real.log (1 + a r i)) atTop (𝓝 c) := by
    apply tendsto_order.2
    constructor
    · intro b hb
      have hη : 0 < (c - b) / (c + 1) := div_pos (sub_pos.mpr hb) (by positivity)
      filter_upwards [hsmall _ hη] with r hr
      have hbound : c - ∑ i, Real.log (1 + a r i) ≤ (c - b) / (c + 1) * c := by
        calc
          _ = ∑ i, (a r i - Real.log (1 + a r i)) := by rw [Finset.sum_sub_distrib, hsum]
          _ ≤ ∑ i, ((c - b) / (c + 1) * a r i) := by
            apply Finset.sum_le_sum; intro i _
            exact (log_one_add_error_bound (ha r i)).2.trans
              (by simpa only [pow_two] using mul_le_mul_of_nonneg_right (hr i).le (ha r i))
          _ = (c - b) / (c + 1) * c := by rw [← Finset.mul_sum, hsum]
      have hstrict : (c - b) / (c + 1) * c < c - b := by
        rw [div_mul_eq_mul_div]
        apply (div_lt_iff₀ (by positivity : 0 < c + 1)).2
        nlinarith only [hb]
      linarith only [hbound, hstrict]
    · intro b hb
      exact Eventually.of_forall fun r => lt_of_le_of_lt (sub_nonneg.mp (herr r)) hb
  -- Exponentiating the logarithmic sums recovers the finite products.
  apply (Real.continuous_exp.continuousAt.tendsto.comp hlog).congr'
  exact Eventually.of_forall fun r => by
    dsimp only [Function.comp_apply]
    rw [Real.exp_sum]
    exact Finset.prod_congr rfl fun i _ =>
      Real.exp_log (lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_right (ha r i)))

/-- Square roots of the exponential-series coefficients are summable,
by the ratio estimate used for the norm majorant in [BI-6.1]. -/
theorem summable_sqrt_pow_div_factorial (x : ℝ) (hx : 0 ≤ x) :
    Summable (fun n : ℕ => Real.sqrt (x ^ n / (Nat.factorial n : ℝ))) := by
  -- Beyond a fixed index the ratio of consecutive square roots is at most one half.
  obtain ⟨M, hM⟩ := exists_nat_gt (4 * x)
  apply summable_of_ratio_norm_eventually_le (r := (1 / 2 : ℝ)) (by norm_num)
  filter_upwards [eventually_ge_atTop M] with n hn
  have hnx : 4 * x ≤ (n + 1 : ℝ) := by
    have hMn : (M : ℝ) ≤ n := Nat.cast_le.mpr hn
    linarith only [hM, hMn]
  have hfac : 0 < (Nat.factorial n : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hnext : x ^ (n + 1) / (Nat.factorial (n + 1) : ℝ) ≤
      (1 / 2 : ℝ) ^ 2 * (x ^ n / (Nat.factorial n : ℝ)) := by
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
    have hden : 0 < (n : ℝ) + 1 := by positivity
    apply (div_le_iff₀ (mul_pos hden hfac)).2
    field_simp
    nlinarith only [hnx, pow_nonneg hx n]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    abs_of_nonneg (Real.sqrt_nonneg _)]
  calc
    _ ≤ Real.sqrt ((1 / 2 : ℝ) ^ 2 * (x ^ n / (Nat.factorial n : ℝ))) :=
      Real.sqrt_le_sqrt hnext
    _ = (1 / 2 : ℝ) * Real.sqrt (x ^ n / (Nat.factorial n : ℝ)) := by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]

/-- Orthogonal coefficients whose cross moments with the target equal
their squared norms give the exact finite remainder in [BI-6.1]. -/
theorem norm_sq_sub_sum_of_orthogonal {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (x : E) (v : ℕ → E)
    (horth : ∀ n j, n ≠ j → inner ℝ (v n) (v j) = 0)
    (hcross : ∀ n, inner ℝ x (v n) = ‖v n‖ ^ 2) (N : ℕ) :
    ‖x - ∑ n ∈ Finset.range N, v n‖ ^ 2 = ‖x‖ ^ 2 -
      ∑ n ∈ Finset.range N, ‖v n‖ ^ 2 := by
  have hnorm : ‖∑ n ∈ Finset.range N, v n‖ ^ 2 =
      ∑ n ∈ Finset.range N, ‖v n‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    apply Finset.sum_congr rfl; intro n hn
    rw [inner_sum, Finset.sum_eq_single n]
    · exact real_inner_self_eq_norm_sq _
    · exact fun j _ hjn => horth n j hjn.symm
    · exact fun h => (h hn).elim
  rw [norm_sub_sq_real, hnorm, inner_sum]
  simp_rw [hcross]
  ring

/-- The variance identity identifies the L² limit of an orthogonal
summable series. This closes the finite-product argument of [BI-6.1]. -/
theorem hasSum_of_orthogonal_cross_moments {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (x : E) (v : ℕ → E)
    (horth : ∀ n j, n ≠ j → inner ℝ (v n) (v j) = 0)
    (hcross : ∀ n, inner ℝ x (v n) = ‖v n‖ ^ 2)
    (hsum : Summable (fun n => ‖v n‖))
    (hvariance : HasSum (fun n => ‖v n‖ ^ 2) (‖x‖ ^ 2)) : HasSum v x := by
  apply (hasSum_iff_tendsto_nat_of_summable_norm hsum).2
  apply tendsto_iff_norm_sub_tendsto_zero.2
  have hsq : Tendsto (fun N => ‖x - ∑ n ∈ Finset.range N, v n‖ ^ 2) atTop (𝓝 0) := by
    simp_rw [norm_sq_sub_sum_of_orthogonal x v horth hcross]
    have hh : Tendsto (fun N => ‖x‖ ^ 2 - ∑ n ∈ Finset.range N, ‖v n‖ ^ 2)
        atTop (𝓝 (‖x‖ ^ 2 - ‖x‖ ^ 2)) :=
      tendsto_const_nhds.sub hvariance.tendsto_sum_nat
    rwa [sub_self] at hh
  have hh : Tendsto (fun N => Real.sqrt (‖x - ∑ n ∈ Finset.range N, v n‖ ^ 2))
      atTop (𝓝 (Real.sqrt 0)) := Real.continuous_sqrt.continuousAt.tendsto.comp hsq
  simp only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] at hh
  exact hh.congr' (Eventually.of_forall fun N => norm_sub_rev _ _)

/-- In an orthogonal convergent series, the inner product of the sum
with one term is that term's squared norm ([BI-6.1]). -/
theorem inner_sum_eq_norm_sq_of_orthogonal {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (x : E) (v : ℕ → E) (hsum : HasSum v x)
    (horth : ∀ n j, n ≠ j → inner ℝ (v n) (v j) = 0) (n : ℕ) :
    inner ℝ x (v n) = ‖v n‖ ^ 2 := by
  have hlim : Tendsto (fun N => inner ℝ (∑ j ∈ Finset.range N, v j) (v n))
      atTop (𝓝 (inner ℝ x (v n))) := hsum.tendsto_sum_nat.inner tendsto_const_nhds
  apply tendsto_nhds_unique hlim
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop n] with N hN
  rw [sum_inner, Finset.sum_eq_single n]
  · exact (real_inner_self_eq_norm_sq _).symm
  · exact fun j _ hjn => horth j n hjn
  · exact fun h => (h (Finset.mem_range.mpr hN)).elim

/-- Finite products over orthogonal pieces of one test converge to its
Wick exponential in `L²` when the largest piece variance tends to zero.
This is the finite-product limit in [BI-6.1]; A6A supplies these hypotheses
for ordered time partitions of shrinking mesh. -/
theorem gaussianCellProduct_tendsto_wickExp_of_small_variance
    {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [MeasurableSpace Ω] (P : Measure Ω) (W : H → Ω → ℝ)
    (hW : IsIsonormalProcess P W) (k : H)
    (m : ℕ → ℕ) (f : (r : ℕ) → Fin (m r) → H)
    (hsum : ∀ r, (∑ i, f r i) = k)
    (horth : ∀ r, Pairwise (fun i j => inner ℝ (f r i) (f r j) = 0))
    (hsmall : ∀ η : ℝ, 0 < η → ∀ᶠ r in atTop, ∀ i, ‖f r i‖ ^ 2 < η) :
    (∀ r, MemLp (gaussianCellProduct W (f r)) 2 P) ∧
    MemLp (wickExp W k) 2 P ∧
    Tendsto (fun r => eLpNorm
      (fun ω => wickExp W k ω - gaussianCellProduct W (f r) ω) 2 P)
      atTop (𝓝 0) := by
  -- Orthogonality fixes the total variance of every cell decomposition.
  have hvariance (r : ℕ) : ∑ i, ‖f r i‖ ^ 2 = ‖k‖ ^ 2 := by
    rw [← norm_sum_sq_of_pairwise_inner_eq_zero _ (horth r), hsum]
  have hprod := variance_product_tendsto_exp (‖k‖ ^ 2) (sq_nonneg _) m
    (fun r i => ‖f r i‖ ^ 2) (fun _ _ => sq_nonneg _) hvariance hsmall
  have hm (r : ℕ) := gaussianCellProduct_moments_and_error_provider P W hW (m r) (f r) (horth r)
  have hd (r : ℕ) : MemLp (fun ω => wickExp W k ω - gaussianCellProduct W (f r) ω) 2 P := by
    simpa only [hsum] using (hm r).2.1
  refine ⟨fun r => (hm r).1, memLp_two_wickExp P W hW k, ?_⟩
  -- The exact squared error is the difference between exponential and product.
  have herror (r : ℕ) : (∫ ω, (wickExp W k ω - gaussianCellProduct W (f r) ω) ^ 2 ∂P) =
      Real.exp (‖k‖ ^ 2) - ∏ i, (1 + ‖f r i‖ ^ 2) := by
    simpa only [hsum] using (hm r).2.2.2.2.2.2.2
  have hlim : Tendsto (fun r => ∫ ω, (wickExp W k ω - gaussianCellProduct W (f r) ω) ^ 2 ∂P)
      atTop (𝓝 0) := by
    simp_rw [herror]
    have ht : Tendsto (fun r => Real.exp (‖k‖ ^ 2) - ∏ i, (1 + ‖f r i‖ ^ 2))
        atTop (𝓝 (Real.exp (‖k‖ ^ 2) - Real.exp (‖k‖ ^ 2))) :=
      tendsto_const_nhds.sub hprod
    rw [sub_self] at ht
    exact ht
  -- Taking the continuous square root converts second moments to L² norms.
  have hnorm (r : ℕ) : eLpNorm
      (fun ω => wickExp W k ω - gaussianCellProduct W (f r) ω) 2 P =
      ENNReal.ofReal ((∫ ω, (wickExp W k ω - gaussianCellProduct W (f r) ω) ^ 2 ∂P) ^ (2 : ℝ)⁻¹) := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] using
      (hd r).eLpNorm_eq_integral_rpow_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) ENNReal.ofNat_ne_top
  simp_rw [hnorm]
  have hp := (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹)).tendsto 0
  simpa only [Real.zero_rpow (by norm_num : (2 : ℝ)⁻¹ ≠ 0), ENNReal.ofReal_zero, Function.comp_apply]
    using ENNReal.tendsto_ofReal (hp.comp hlim)

/-- The exponential variance series and the series of its square roots
are summable. The square root of the variance tail tends to zero.
These are the numerical majorants in [BI-6.1], valid also for `R = 0`.
K14a uses a bound `R` on the frozen path-test norm. -/
theorem wick_tail_majorant (R : ℝ) :
    HasSum (fun n : ℕ => R ^ (2 * n) / (Nat.factorial n : ℝ))
      (Real.exp (R ^ 2)) ∧
    Summable (fun n : ℕ => Real.sqrt (R ^ (2 * n) / (Nat.factorial n : ℝ))) ∧
    Tendsto (fun N : ℕ => Real.sqrt
      (∑' j : ℕ, R ^ (2 * (N + 1 + j)) / (Nat.factorial (N + 1 + j) : ℝ)))
      atTop (𝓝 0) := by
  -- The variance series is the exponential series at R².
  have hexp : HasSum (fun n : ℕ => R ^ (2 * n) / (Nat.factorial n : ℝ)) (Real.exp (R ^ 2)) := by
    simpa only [pow_mul, Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (R ^ 2)
  refine ⟨hexp, ?_, ?_⟩
  · simpa only [pow_mul] using summable_sqrt_pow_div_factorial (R ^ 2) (sq_nonneg R)
  · -- A summable series has tails tending to zero; square root is continuous at zero.
    have ht := _root_.tendsto_sum_nat_add (f := fun n : ℕ =>
      R ^ (2 * n) / (Nat.factorial n : ℝ))
    have htail : Tendsto (fun N : ℕ => ∑' j : ℕ,
        R ^ (2 * (N + 1 + j)) / (Nat.factorial (N + 1 + j) : ℝ)) atTop (𝓝 0) := by
      have ht' : Tendsto (fun N : ℕ => ∑' j : ℕ,
          R ^ (2 * (j + (N + 1))) / (Nat.factorial (j + (N + 1)) : ℝ)) atTop (𝓝 0) :=
        ht.comp (tendsto_add_atTop_nat 1)
      convert ht' using 1
      funext N
      exact tsum_congr fun j => by rw [Nat.add_comm j (N + 1)]
    have ht' : Tendsto (fun N : ℕ => Real.sqrt (∑' j : ℕ,
        R ^ (2 * (N + 1 + j)) / (Nat.factorial (N + 1 + j) : ℝ))) atTop (𝓝 (Real.sqrt 0)) :=
      Real.continuous_sqrt.continuousAt.tendsto.comp htail
    rw [Real.sqrt_zero] at ht'
    exact ht'

/-- Cutting a test to expanding bounded time intervals converges in L².
This extends the bounded-time argument of [BI-6.1] to arbitrary tests. -/
theorem tendsto_timeCellPart_Ioc
    {S : Type*} [MeasurableSpace S] (ν : Measure S) [SigmaFinite ν]
    (k : Lp ℝ 2 ((volume : Measure ℝ).prod ν)) :
    Tendsto (fun r : ℕ => timeCellPart ν (Set.Ioc (-(r + 1 : ℝ)) (r + 1))
      measurableSet_Ioc k) atTop (𝓝 k) := by
  let μ := (volume : Measure ℝ).prod ν
  let f (r : ℕ) := timeCellPart ν (Set.Ioc (-(r + 1 : ℝ)) (r + 1)) measurableSet_Ioc k
  have hf (r : ℕ) : (f r : (ℝ × S) → ℝ) =ᵐ[μ]
      (Set.Ioc (-(r + 1 : ℝ)) (r + 1) ×ˢ Set.univ).indicator (fun z => k z) :=
    MemLp.coeFn_toLp _
  -- The squared error is bounded by the squared original test.
  have hbound (r : ℕ) : ∀ᵐ z ∂μ, ‖(f r - k) z ^ 2‖ ≤ k z ^ 2 := by
    filter_upwards [Lp.coeFn_sub (f r) k, hf r] with z hz hr
    rw [hz, Pi.sub_apply, hr, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    by_cases h : z ∈ Set.Ioc (-(r + 1 : ℝ)) (r + 1) ×ˢ Set.univ
    · rw [Set.indicator_of_mem h, sub_self, zero_pow (by norm_num : (2 : ℕ) ≠ 0)]
      exact sq_nonneg _
    · rw [Set.indicator_of_notMem h, zero_sub, neg_sq]
  have hpoint : ∀ᵐ z ∂μ, Tendsto (fun r => (f r - k) z ^ 2) atTop (𝓝 0) := by
    filter_upwards [ae_all_iff.mpr hf,
      ae_all_iff.mpr (fun r => Lp.coeFn_sub (f r) k)] with z hz hs
    obtain ⟨N, hN⟩ := exists_nat_gt |z.1|
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop N] with r hr
    have hNr : (N : ℝ) ≤ r := Nat.cast_le.mpr hr
    have hmem : z ∈ Set.Ioc (-(r + 1 : ℝ)) (r + 1) ×ˢ Set.univ :=
      ⟨⟨by linarith only [neg_abs_le z.1, hN, hNr],
        by linarith only [le_abs_self z.1, hN, hNr]⟩, Set.mem_univ _⟩
    rw [hs r, Pi.sub_apply, hz r, Set.indicator_of_mem hmem, sub_self]
    norm_num
  have hi := tendsto_integral_of_dominated_convergence (fun z => k z ^ 2)
    (fun r => ((Lp.memLp (f r - k)).integrable_sq).aestronglyMeasurable)
    (Lp.memLp k).integrable_sq hbound hpoint
  have hn (r : ℕ) : ‖f r - k‖ ^ 2 = ∫ z, (f r - k) z ^ 2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    exact integral_congr_ae (ae_of_all _ fun z => by
      simp only [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs])
  apply tendsto_iff_norm_sub_tendsto_zero.2
  have hsq : Tendsto (fun r => ‖f r - k‖ ^ 2) atTop (𝓝 0) := by
    change Tendsto (fun r => ∫ z, (f r - k) z ^ 2 ∂μ) atTop (𝓝 (∫ _ : ℝ × S, (0 : ℝ) ∂μ)) at hi
    simp_rw [← hn] at hi
    simpa only [integral_zero] using hi
  simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
    Real.continuous_sqrt.continuousAt.tendsto.comp hsq

/-- Chronological tensor classes depend continuously on the underlying test,
with the same specified representatives at every order ([BI-6.1]). -/
theorem tendsto_chronological_tensor
    {S : Type*} [MeasurableSpace S] (ν : Measure S) [SigmaFinite ν]
    (k : ℕ → Lp ℝ 2 ((volume : Measure ℝ).prod ν))
    (l : Lp ℝ 2 ((volume : Measure ℝ).prod ν)) (hk : Tendsto k atTop (𝓝 l))
    (n : ℕ)
    (G : ℕ → Lp ℝ 2 (Measure.pi (fun _ : Fin n => (volume : Measure ℝ).prod ν)))
    (F : Lp ℝ 2 (Measure.pi (fun _ : Fin n => (volume : Measure ℝ).prod ν)))
    (hG : ∀ r, (G r : (Fin n → ℝ × S) → ℝ) =ᵐ[
      Measure.pi (fun _ : Fin n => (volume : Measure ℝ).prod ν)]
        chronologicalTensorKernel (k r : (ℝ × S) → ℝ) n)
    (hF : (F : (Fin n → ℝ × S) → ℝ) =ᵐ[
      Measure.pi (fun _ : Fin n => (volume : Measure ℝ).prod ν)]
        chronologicalTensorKernel (l : (ℝ × S) → ℝ) n) :
    Tendsto G atTop (𝓝 F) := by
  let μ := (volume : Measure ℝ).prod ν
  let Q := Measure.pi (fun _ : Fin n => μ)
  let A := {z : Fin n → ℝ × S | StrictMono (fun i => (z i).1)}
  have hA : MeasurableSet A := by
    have he : A = ⋂ i : Fin n, ⋂ j : Fin n, {z | i < j → (z i).1 < (z j).1} := by
      ext z; simp only [A, Set.mem_ofPred_eq, Set.mem_iInter]; rfl
    rw [he]
    apply MeasurableSet.iInter; intro i
    apply MeasurableSet.iInter; intro j
    by_cases hij : i < j
    · simpa only [hij, true_implies, Function.comp_def] using measurableSet_lt
        (measurable_fst.comp (measurable_pi_apply i))
        (measurable_fst.comp (measurable_pi_apply j))
    · simp only [hij, false_implies, Set.ofPred_true, MeasurableSet.univ]
  have he (u : Lp ℝ 2 μ) (V : Lp ℝ 2 Q)
      (hV : (V : (Fin n → ℝ × S) → ℝ) =ᵐ[Q]
        chronologicalTensorKernel (u : (ℝ × S) → ℝ) n) :
      lpRestriction Q A hA (tensorLp μ n (fun _ => u)) = V := by
    apply Lp.ext
    filter_upwards [lpRestriction_coe Q A hA (tensorLp μ n (fun _ => u)),
      (tensorLp_spec μ n (fun _ => u)).1, hV] with z hz ht hv
    rw [hz, hv]
    by_cases h : z ∈ A
    · rw [Set.indicator_of_mem h, ht]
      exact (ite_eq_left h).symm
    · rw [Set.indicator_of_notMem h]
      exact (ite_eq_right h).symm
  have ht := (lpRestriction Q A hA).continuous.continuousAt.tendsto.comp
    ((continuous_tensorLp μ n).continuousAt.tendsto.comp (tendsto_pi_nhds.mpr fun _ => hk))
  simpa only [Function.comp_def, he _ F hF, he _ _ (hG _)] using ht

/-- Specified L² versions of two Wick exponentials have the Gaussian overlap
moment. This identifies the same witnesses in the limits of [BI-6.1]. -/
theorem inner_wickExp_of_ae
    {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [MeasurableSpace Ω] (P : Measure Ω) (W : H → Ω → ℝ)
    (hW : IsIsonormalProcess P W) (u v : H) (E F : Lp ℝ 2 P)
    (hE : (E : Ω → ℝ) =ᵐ[P] wickExp W u)
    (hF : (F : Ω → ℝ) =ᵐ[P] wickExp W v) :
    inner ℝ E F = Real.exp (inner ℝ u v) := by
  rw [L2.inner_def]
  calc
    _ = ∫ ω, wickExp W u ω * wickExp W v ω ∂P := by
      apply integral_congr_ae
      filter_upwards [hE, hF] with ω hu hv
      rw [hu, hv, Real.inner_apply]
    _ = _ := (integral_mul_wickExp P W hW u v).2

/-- The empty chronological tensor integrates to one, including for an
arbitrary supplied representative, as required in [BI-6.1]. -/
theorem offDiagonal_integral_chronological_zero
    {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω]
    (ν : Measure S) [SigmaFinite ν] (P : Measure Ω)
    (W : Lp ℝ 2 ((volume : Measure ℝ).prod ν) → Ω → ℝ)
    (hW : IsIsonormalProcess P W)
    (I : Lp ℝ 2 (Measure.pi (fun _ : Fin 0 => (volume : Measure ℝ).prod ν)) →L[ℝ]
      Lp ℝ 2 P)
    (hI : IsOffDiagonalMultipleWienerIntegral ((volume : Measure ℝ).prod ν) P W 0 I)
    (k : Lp ℝ 2 ((volume : Measure ℝ).prod ν))
    (G : Lp ℝ 2 (Measure.pi (fun _ : Fin 0 => (volume : Measure ℝ).prod ν)))
    (hG : (G : (Fin 0 → ℝ × S) → ℝ) =ᵐ[
      Measure.pi (fun _ : Fin 0 => (volume : Measure ℝ).prod ν)]
        chronologicalTensorKernel (k : (ℝ × S) → ℝ) 0) :
    (I G : Ω → ℝ) =ᵐ[P] (fun _ => 1) := by
  obtain ⟨_, F, hF, hIF, _⟩ := offDiagonal_integral_tensorKernel_provider
    ((volume : Measure ℝ).prod ν) P W hW 0 I hI
    (fun _ => ∅) (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
    (fun _ : Fin 0 => k) (fun i => Fin.elim0 i)
  have heq : G = F := by
    apply Lp.ext
    filter_upwards [hG, hF] with z hg hf
    rw [hg, hf, chronologicalTensorKernel,
      ite_eq_left (show StrictMono (fun i : Fin 0 => (z i).1) from fun i => Fin.elim0 i)]
    rfl
  rw [heq]
  simpa only [Fin.prod_univ_zero] using hIF

/-- Wick exponential classes converge when their tests converge in the
Hilbert space. This supplies the time-truncation limit in [BI-6.1]. -/
theorem tendsto_wickExp_toLp
    {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [MeasurableSpace Ω] (P : Measure Ω) (W : H → Ω → ℝ)
    (hW : IsIsonormalProcess P W) (k : ℕ → H) (l : H)
    (hk : Tendsto k atTop (𝓝 l)) :
    Tendsto (fun r => (memLp_two_wickExp P W hW (k r)).toLp (wickExp W (k r)))
      atTop (𝓝 ((memLp_two_wickExp P W hW l).toLp (wickExp W l))) := by
  let E (u : H) : Lp ℝ 2 P := (memLp_two_wickExp P W hW u).toLp (wickExp W u)
  have hi (u v : H) : inner ℝ (E u) (E v) = Real.exp (inner ℝ u v) :=
    inner_wickExp_of_ae P W hW u v (E u) (E v)
      (memLp_two_wickExp P W hW u).coeFn_toLp (memLp_two_wickExp P W hW v).coeFn_toLp
  -- The two-test Gaussian moment identifies the squared L² difference.
  have hn (u v : H) : ‖E u - E v‖ ^ 2 =
      Real.exp (‖u‖ ^ 2) + Real.exp (‖v‖ ^ 2) - 2 * Real.exp (inner ℝ u v) := by
    rw [norm_sub_sq_real, ← real_inner_self_eq_norm_sq (E u),
      ← real_inner_self_eq_norm_sq (E v), hi, hi, hi,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    ring
  have hs : Tendsto (fun r => ‖E (k r) - E l‖ ^ 2) atTop (𝓝 0) := by
    simp_rw [hn]
    have ht := ((Real.continuous_exp.continuousAt.tendsto.comp (hk.norm.pow 2)).add_const
      (Real.exp (‖l‖ ^ 2))).sub ((Real.continuous_exp.continuousAt.tendsto.comp
        (hk.inner (tendsto_const_nhds (x := l)))).const_mul 2)
    simpa only [Function.comp_def, real_inner_self_eq_norm_sq, two_mul, sub_self] using ht
  apply tendsto_iff_norm_sub_tendsto_zero.2
  simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
    Real.continuous_sqrt.continuousAt.tendsto.comp hs

end GaussianAnalysis

end
