module

public import GaussianAnalysis.MultipleIntegral.BoundedTimeExpansion
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Wick expansions and summable L² tails

General Gaussian statements for the chronological expansion in [BI-6.1].
The bounded-time construction extends to arbitrary tests by time truncation.
-/

@[expose] public section

namespace GaussianAnalysis

open MeasureTheory Filter
open scoped ENNReal Topology

/-- Finite products over orthogonal pieces of one test converge to its
Wick exponential in `L²` when the largest piece variance tends to zero.
This is the finite-product limit in [BI-6.1]; A6A supplies these hypotheses
for ordered time partitions of shrinking mesh. -/
theorem gaussianCellProduct_tendsto_wickExp_provider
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
  exact gaussianCellProduct_tendsto_wickExp_of_small_variance P W hW k m f hsum horth hsmall

/-- The exponential variance series and the series of its square roots
are summable. The square root of the variance tail tends to zero.
These are the numerical majorants in [BI-6.1], valid also for `R = 0`.
K14a uses a bound `R` on the frozen path-test norm. -/
theorem summable_wick_tail_majorant_provider (R : ℝ) :
    HasSum (fun n : ℕ => R ^ (2 * n) / (Nat.factorial n : ℝ))
      (Real.exp (R ^ 2)) ∧
    Summable (fun n : ℕ => Real.sqrt (R ^ (2 * n) / (Nat.factorial n : ℝ))) ∧
    Tendsto (fun N : ℕ => Real.sqrt
      (∑' j : ℕ, R ^ (2 * (N + 1 + j)) / (Nat.factorial (N + 1 + j) : ℝ)))
      atTop (𝓝 0) := by
  exact wick_tail_majorant R

/-- The Wick exponential is the `L²` sum of chronological tensor
integrals with coefficient one. Each term has squared norm
`‖k‖^(2*n)/n!`, different orders are orthogonal, and order zero is one.
The term norms themselves are summable, permitting K14a's Bochner
integration of the series in [BI-6.1]. All `L²` classes are identified by
their literal almost-everywhere formulas. -/
theorem exists_wickExp_chronological_expansion_provider
    {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω]
    (ν : Measure S) [SigmaFinite ν] (P : Measure Ω)
    (W : Lp ℝ 2 ((volume : Measure ℝ).prod ν) → Ω → ℝ)
    (hW : IsIsonormalProcess P W)
    (I : (n : ℕ) →
      Lp ℝ 2 (Measure.pi (fun _ : Fin n => (volume : Measure ℝ).prod ν)) →L[ℝ]
        Lp ℝ 2 P)
    (hI : ∀ n, IsOffDiagonalMultipleWienerIntegral
      ((volume : Measure ℝ).prod ν) P W n (I n))
    (k : Lp ℝ 2 ((volume : Measure ℝ).prod ν)) :
    ∃ (G : (n : ℕ) →
        Lp ℝ 2 (Measure.pi (fun _ : Fin n => (volume : Measure ℝ).prod ν)))
      (E : Lp ℝ 2 P),
      (∀ n, (G n : (Fin n → ℝ × S) → ℝ) =ᵐ[
        Measure.pi (fun _ : Fin n => (volume : Measure ℝ).prod ν)]
          chronologicalTensorKernel (k : (ℝ × S) → ℝ) n) ∧
      (E : Ω → ℝ) =ᵐ[P] wickExp W k ∧
      (I 0 (G 0) : Ω → ℝ) =ᵐ[P] (fun _ => 1) ∧
      (∀ n, ‖I n (G n)‖ ^ 2 = ‖k‖ ^ (2 * n) / (Nat.factorial n : ℝ)) ∧
      (∀ n j, n ≠ j → inner ℝ (I n (G n)) (I j (G j)) = 0) ∧
      Summable (fun n => ‖I n (G n)‖) ∧
      HasSum (fun n => I n (G n)) E := by
  classical
  let μ := (volume : Measure ℝ).prod ν
  -- The chronological classes and their factorial norms are supplied by A6A.
  choose F G hF hG hrelation hFnorm hGnorm hIFnorm hIGnorm using
    fun n => tensorKernel_chronological_normalization_provider ν P W hW n (I n) (hI n) k
  let v (n : ℕ) := I n (G n)
  have hvnorm (n : ℕ) : ‖v n‖ = Real.sqrt (‖k‖ ^ (2 * n) / (Nat.factorial n : ℝ)) := by
    rw [← hIGnorm n, Real.sqrt_sq (norm_nonneg _)]
  have hnormsum : Summable (fun n => ‖v n‖) := by
    simp_rw [hvnorm]
    exact (summable_wick_tail_majorant_provider ‖k‖).2.1
  have hw := memLp_two_wickExp P W hW k
  let E : Lp ℝ 2 P := hw.toLp (wickExp W k)
  have hE : (E : Ω → ℝ) =ᵐ[P] wickExp W k := hw.coeFn_toLp
  -- Apply the shrinking-mesh expansion on each bounded time truncation.
  let kt (r : ℕ) := timeCellPart ν (Set.Ioc (-(r + 1 : ℝ)) (r + 1)) measurableSet_Ioc k
  have hsupport (r : ℕ) : ∀ᵐ z ∂μ,
      z.1 ∉ Set.Ioc (-(r + 1 : ℝ)) (r + 1) → kt r z = 0 := by
    filter_upwards [(show MemLp
      ((Set.Ioc (-(r + 1 : ℝ)) (r + 1) ×ˢ Set.univ).indicator (fun z => k z)) 2 μ from
      (Lp.memLp k).indicator (measurableSet_Ioc.prod MeasurableSet.univ)).coeFn_toLp]
      with z hz hn
    exact hz.trans (Set.indicator_of_notMem (fun h => hn h.1) _)
  choose Gt Et hGt hEt _ _ hortht _ hsumt using fun r =>
    exists_wickExp_chronological_expansion_of_time_support ν P W hW I hI (kt r)
      (-(r + 1 : ℝ)) (r + 1) (by
        have h : (0 : ℝ) < r + 1 := by positivity
        linarith only [h])
      (hsupport r)
  -- Tensor continuity and Gaussian second moments pass to the same full-time classes.
  have hk : Tendsto kt atTop (𝓝 k) := tendsto_timeCellPart_Ioc ν k
  have hKv (n : ℕ) : Tendsto (fun r => I n (Gt r n)) atTop (𝓝 (v n)) :=
    (I n).continuous.continuousAt.tendsto.comp
      (tendsto_chronological_tensor ν kt k hk n (fun r => Gt r n) (G n)
        (fun r => hGt r n) (hG n))
  have hEt (r : ℕ) : Et r = (memLp_two_wickExp P W hW (kt r)).toLp (wickExp W (kt r)) :=
    Lp.ext ((hEt r).trans (memLp_two_wickExp P W hW (kt r)).coeFn_toLp.symm)
  have hElim : Tendsto Et atTop (𝓝 E) := by
    have ht := tendsto_wickExp_toLp P W hW kt k hk
    exact ht.congr' (Eventually.of_forall fun r => (hEt r).symm)
  have hvorth (n j : ℕ) (hnj : n ≠ j) : inner ℝ (v n) (v j) = 0 :=
    tendsto_nhds_unique ((hKv n).inner (hKv j))
      (tendsto_const_nhds.congr' (Eventually.of_forall fun r => (hortht r n j hnj).symm))
  have hcross (n : ℕ) : inner ℝ E (v n) = ‖v n‖ ^ 2 := by
    have hr (r : ℕ) : inner ℝ (Et r) (I n (Gt r n)) = ‖I n (Gt r n)‖ ^ 2 :=
      inner_sum_eq_norm_sq_of_orthogonal (Et r) (fun j => I j (Gt r j))
        (hsumt r) (hortht r) n
    exact tendsto_nhds_unique ((hElim.inner (hKv n)).congr' (Eventually.of_forall hr))
      ((hKv n).norm.pow 2)
  have hEnorm : ‖E‖ ^ 2 = Real.exp (‖k‖ ^ 2) := by
    rw [← real_inner_self_eq_norm_sq, inner_wickExp_of_ae P W hW k k E E hE hE,
      real_inner_self_eq_norm_sq]
  have hvariance : HasSum (fun n => ‖v n‖ ^ 2) (‖E‖ ^ 2) := by
    simp only [v, hIGnorm, hEnorm]
    exact (summable_wick_tail_majorant_provider ‖k‖).1
  have hvsum : HasSum v E := hasSum_of_orthogonal_cross_moments E v hvorth hcross hnormsum hvariance
  -- The empty tensor is sent to the constant one by the off-diagonal rule.
  exact ⟨G, E, hG, hE,
    offDiagonal_integral_chronological_zero ν P W hW (I 0) (hI 0) k (G 0) (hG 0),
    hIGnorm, hvorth, hnormsum, hvsum⟩

/-- The Wick exponential is the `L²` sum of the full symmetric tensor
integrals with coefficient `1/n!`. The unscaled integral has squared norm
`n! * ‖k‖^(2*n)`; different orders are orthogonal, and order zero is one.
This records the symmetric convention behind [BI-6.1], without requiring
the spatial measure to be atomless: Lebesgue time supplies null diagonals. -/
theorem exists_wickExp_symmetric_expansion_provider
    {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω]
    (ν : Measure S) [SigmaFinite ν] (P : Measure Ω)
    (W : Lp ℝ 2 ((volume : Measure ℝ).prod ν) → Ω → ℝ)
    (hW : IsIsonormalProcess P W)
    (I : (n : ℕ) →
      Lp ℝ 2 (Measure.pi (fun _ : Fin n => (volume : Measure ℝ).prod ν)) →L[ℝ]
        Lp ℝ 2 P)
    (hI : ∀ n, IsOffDiagonalMultipleWienerIntegral
      ((volume : Measure ℝ).prod ν) P W n (I n))
    (k : Lp ℝ 2 ((volume : Measure ℝ).prod ν)) :
    ∃ (F : (n : ℕ) →
        Lp ℝ 2 (Measure.pi (fun _ : Fin n => (volume : Measure ℝ).prod ν)))
      (E : Lp ℝ 2 P),
      (∀ n, (F n : (Fin n → ℝ × S) → ℝ) =ᵐ[
        Measure.pi (fun _ : Fin n => (volume : Measure ℝ).prod ν)]
          tensorKernel (fun _ => (k : (ℝ × S) → ℝ))) ∧
      (E : Ω → ℝ) =ᵐ[P] wickExp W k ∧
      (I 0 (F 0) : Ω → ℝ) =ᵐ[P] (fun _ => 1) ∧
      (∀ n, ‖I n (F n)‖ ^ 2 = (Nat.factorial n : ℝ) * ‖k‖ ^ (2 * n)) ∧
      (∀ n j, n ≠ j → inner ℝ (I n (F n)) (I j (F j)) = 0) ∧
      Summable (fun n => ‖(Nat.factorial n : ℝ)⁻¹ • I n (F n)‖) ∧
      HasSum (fun n => (Nat.factorial n : ℝ)⁻¹ • I n (F n)) E := by
  classical
  -- First use the chronological convention established by the cell products.
  obtain ⟨G, E, hG, hE, hzero, _, horth, hnormsum, hsum⟩ :=
    exists_wickExp_chronological_expansion_provider ν P W hW I hI k
  choose F G' hF hG' hrelation hFnorm hGnorm hIFnorm hIGnorm using
    fun n => tensorKernel_chronological_normalization_provider ν P W hW n (I n) (hI n) k
  have heq (n : ℕ) : G' n = G n := Lp.ext ((hG' n).trans (hG n).symm)
  -- Symmetrization multiplies each chronological integral by n!.
  have hscaled (n : ℕ) : (Nat.factorial n : ℝ)⁻¹ • I n (F n) = I n (G n) := by
    rw [hrelation, heq, smul_smul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), one_smul]
  refine ⟨F, E, hF, hE, ?_, hIFnorm, ?_, ?_, ?_⟩
  · have hz := hscaled 0
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, one_smul] at hz
    rw [hz]
    exact hzero
  · intro n j hnj
    rw [hrelation, hrelation, heq, heq, real_inner_smul_left, real_inner_smul_right, horth n j hnj,
      mul_zero, mul_zero]
  · simpa only [hscaled] using hnormsum
  · exact hsum.congr_fun hscaled

/-- After retaining orders zero through `N`, the squared `L²` error
is exactly the exponential-series tail. Every expectation is absolutely
integrable. This is the chronological tail formula of [BI-6.1]. The
supplied `G` is merely any `L²` representative of the displayed literal
kernels, as constructed by the expansion theorem; no convergence or
estimate is assumed. -/
theorem wickExp_chronological_partialSum_error_provider
    {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω]
    (ν : Measure S) [SigmaFinite ν] (P : Measure Ω)
    (W : Lp ℝ 2 ((volume : Measure ℝ).prod ν) → Ω → ℝ)
    (hW : IsIsonormalProcess P W)
    (I : (n : ℕ) →
      Lp ℝ 2 (Measure.pi (fun _ : Fin n => (volume : Measure ℝ).prod ν)) →L[ℝ]
        Lp ℝ 2 P)
    (hI : ∀ n, IsOffDiagonalMultipleWienerIntegral
      ((volume : Measure ℝ).prod ν) P W n (I n))
    (k : Lp ℝ 2 ((volume : Measure ℝ).prod ν))
    (G : (n : ℕ) →
      Lp ℝ 2 (Measure.pi (fun _ : Fin n => (volume : Measure ℝ).prod ν)))
    (hG : ∀ n, (G n : (Fin n → ℝ × S) → ℝ) =ᵐ[
      Measure.pi (fun _ : Fin n => (volume : Measure ℝ).prod ν)]
        chronologicalTensorKernel (k : (ℝ × S) → ℝ) n)
    (N : ℕ) :
    MemLp (fun ω => wickExp W k ω -
      ∑ n ∈ Finset.range (N + 1), (I n (G n) : Ω → ℝ) ω) 2 P ∧
    Integrable (fun ω => (wickExp W k ω -
      ∑ n ∈ Finset.range (N + 1), (I n (G n) : Ω → ℝ) ω) ^ 2) P ∧
    (∫ ω, (wickExp W k ω -
      ∑ n ∈ Finset.range (N + 1), (I n (G n) : Ω → ℝ) ω) ^ 2 ∂P) =
      Real.exp (‖k‖ ^ 2) -
        ∑ n ∈ Finset.range (N + 1), ‖k‖ ^ (2 * n) / (Nat.factorial n : ℝ) ∧
    (∫ ω, (wickExp W k ω -
      ∑ n ∈ Finset.range (N + 1), (I n (G n) : Ω → ℝ) ω) ^ 2 ∂P) =
      ∑' j : ℕ, ‖k‖ ^ (2 * (N + 1 + j)) / (Nat.factorial (N + 1 + j) : ℝ) := by
  classical
  obtain ⟨G', E, hG', hE, _, hnorm, horth, _, hsum⟩ :=
    exists_wickExp_chronological_expansion_provider ν P W hW I hI k
  have hsame : G' = G := funext fun n => Lp.ext ((hG' n).trans (hG n).symm)
  rw [hsame] at hnorm horth hsum
  let v (n : ℕ) := I n (G n)
  let U : Lp ℝ 2 P := E - ∑ n ∈ Finset.range (N + 1), v n
  let error (ω : Ω) := wickExp W k ω - ∑ n ∈ Finset.range (N + 1), (v n : Ω → ℝ) ω
  -- Identify the actual remainder as an L² class before evaluating its moment.
  have hU : (U : Ω → ℝ) =ᵐ[P] error := by
    filter_upwards [Lp.coeFn_sub E (∑ n ∈ Finset.range (N + 1), v n), hE,
      Lp.coeFn_finsetSum (Finset.range (N + 1)) v] with ω hsub he hsumω
    rw [hsub, Pi.sub_apply, he, hsumω, Finset.sum_apply]
  have hmem : MemLp error 2 P := (memLp_congr_ae hU).mp (Lp.memLp U)
  have hint : (∫ ω, error ω ^ 2 ∂P) = ‖U‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hU] with ω hω
    rw [hω, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  have hEnorm : ‖E‖ ^ 2 = Real.exp (‖k‖ ^ 2) := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    calc
      _ = ∫ ω, wickExp W k ω ^ 2 ∂P := by
        apply integral_congr_ae
        filter_upwards [hE] with ω hω
        rw [hω, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
      _ = _ := by
        simpa only [Real.rpow_two, show ((2 : ℝ) ^ 2 - 2) = 2 by norm_num,
          mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using
          (integral_wickExp_rpow_provider P W hW k 2).2
  -- Orthogonality makes the squared error the total variance minus retained orders.
  have hcross (n : ℕ) : inner ℝ E (v n) = ‖v n‖ ^ 2 :=
    inner_sum_eq_norm_sq_of_orthogonal E v hsum horth n
  have herr : (∫ ω, error ω ^ 2 ∂P) = Real.exp (‖k‖ ^ 2) -
      ∑ n ∈ Finset.range (N + 1), ‖k‖ ^ (2 * n) / (Nat.factorial n : ℝ) := by
    rw [hint]
    exact (norm_sq_sub_sum_of_orthogonal E v horth hcross (N + 1)).trans (by
      simp only [hEnorm, v, hnorm])
  have hmajor := (summable_wick_tail_majorant_provider ‖k‖).1
  have hsplit : (∑ n ∈ Finset.range (N + 1), ‖k‖ ^ (2 * n) / (Nat.factorial n : ℝ)) +
      (∑' j : ℕ, ‖k‖ ^ (2 * (N + 1 + j)) / (Nat.factorial (N + 1 + j) : ℝ)) =
        Real.exp (‖k‖ ^ 2) := by
    have hh := hmajor.summable.sum_add_tsum_nat_add (N + 1)
    rw [hmajor.tsum_eq] at hh
    convert hh using 2
    exact tsum_congr fun j => by rw [Nat.add_comm j (N + 1)]
  exact ⟨hmem, hmem.integrable_sq, herr, herr.trans (by linarith only [hsplit])⟩

/-- A norm bound on the test gives a uniform `L²` bound on every
chronological remainder, including the constant term in the partial sum.
Together with `summable_wick_tail_majorant` this tends to zero independently
of the test. In [BI-6.1], `‖k_X‖² = T R_ε(0)` supplies a single `R` for
all frozen reference paths at a fixed mollification scale. -/
theorem wickExp_chronological_uniform_tail_provider
    {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω]
    (ν : Measure S) [SigmaFinite ν] (P : Measure Ω)
    (W : Lp ℝ 2 ((volume : Measure ℝ).prod ν) → Ω → ℝ)
    (hW : IsIsonormalProcess P W)
    (I : (n : ℕ) →
      Lp ℝ 2 (Measure.pi (fun _ : Fin n => (volume : Measure ℝ).prod ν)) →L[ℝ]
        Lp ℝ 2 P)
    (hI : ∀ n, IsOffDiagonalMultipleWienerIntegral
      ((volume : Measure ℝ).prod ν) P W n (I n))
    (k : Lp ℝ 2 ((volume : Measure ℝ).prod ν))
    (G : (n : ℕ) →
      Lp ℝ 2 (Measure.pi (fun _ : Fin n => (volume : Measure ℝ).prod ν)))
    (hG : ∀ n, (G n : (Fin n → ℝ × S) → ℝ) =ᵐ[
      Measure.pi (fun _ : Fin n => (volume : Measure ℝ).prod ν)]
        chronologicalTensorKernel (k : (ℝ × S) → ℝ) n)
    (R : ℝ) (hR : 0 ≤ R) (hbound : ‖k‖ ≤ R) (N : ℕ) :
    eLpNorm (fun ω => wickExp W k ω -
      ∑ n ∈ Finset.range (N + 1), (I n (G n) : Ω → ℝ) ω) 2 P ≤
      ENNReal.ofReal (Real.sqrt
        (∑' j : ℕ, R ^ (2 * (N + 1 + j)) / (Nat.factorial (N + 1 + j) : ℝ))) := by
  -- The exact second moment reduces the estimate to a numerical tail comparison.
  have herr := wickExp_chronological_partialSum_error_provider ν P W hW I hI k G hG N
  let error (ω : Ω) := wickExp W k ω -
    ∑ n ∈ Finset.range (N + 1), (I n (G n) : Ω → ℝ) ω
  have hmoment : (∫ ω, error ω ^ 2 ∂P) = ∑' j : ℕ,
      ‖k‖ ^ (2 * (N + 1 + j)) / (Nat.factorial (N + 1 + j) : ℝ) := herr.2.2.2
  have hs (r : ℝ) : Summable (fun j : ℕ => r ^ (2 * (N + 1 + j)) /
      (Nat.factorial (N + 1 + j) : ℝ)) :=
    (summable_wick_tail_majorant_provider r).1.summable.comp_injective
      (by intro i j hij; omega)
  have htail : (∑' j : ℕ, ‖k‖ ^ (2 * (N + 1 + j)) /
      (Nat.factorial (N + 1 + j) : ℝ)) ≤ ∑' j : ℕ,
        R ^ (2 * (N + 1 + j)) / (Nat.factorial (N + 1 + j) : ℝ) := by
    apply (hs ‖k‖).tsum_le_tsum _ (hs R)
    intro j
    exact div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg k) hbound _) (Nat.cast_nonneg _)
  have hnonneg : 0 ≤ ∑' j : ℕ,
      R ^ (2 * (N + 1 + j)) / (Nat.factorial (N + 1 + j) : ℝ) :=
    tsum_nonneg fun _ => div_nonneg (pow_nonneg hR _) (Nat.cast_nonneg _)
  calc
    eLpNorm error 2 P = ENNReal.ofReal
        ((∫ ω, error ω ^ 2 ∂P) ^ (2 : ℝ)⁻¹) := by
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] using
        herr.1.eLpNorm_eq_integral_rpow_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) ENNReal.ofNat_ne_top
    _ = ENNReal.ofReal (Real.sqrt (∑' j : ℕ,
        ‖k‖ ^ (2 * (N + 1 + j)) / (Nat.factorial (N + 1 + j) : ℝ))) := by
      rw [hmoment, Real.sqrt_eq_rpow, one_div]
    _ ≤ _ := ENNReal.ofReal_le_ofReal ((Real.sqrt_le_sqrt_iff hnonneg).2 htail)

end GaussianAnalysis

end
