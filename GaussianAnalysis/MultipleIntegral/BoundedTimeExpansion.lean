module

public import GaussianAnalysis.MultipleIntegral.ExponentialAux
public import Mathlib.Order.Interval.Set.Union

/-! # The bounded-time Wick expansion

Shrinking ordered time cells, finite Gaussian products and chronological
factorial tails give the expansion in [BI-6.1].
-/

@[expose] public section

namespace GaussianAnalysis

open MeasureTheory Filter
open scoped ENNReal Topology

private theorem exists_ordered_time_partitions (s t : ℝ) (hst : s < t) :
    ∃ (C : (r : ℕ) → Fin (r + 1) → Set ℝ) (δ : ℕ → ℝ),
      (∀ r, IsOrderedTimeCells (C r)) ∧
      (∀ r, Set.Ioc s t ⊆ ⋃ i, C r i) ∧
      Tendsto δ atTop (𝓝 0) ∧ ∀ r, TimeCellMeshLE (C r) (δ r) := by
  let δ (r : ℕ) := (t - s) / (r + 1 : ℝ)
  let a (r i : ℕ) := s + i * δ r
  let C (r : ℕ) (i : Fin (r + 1)) := Set.Ioc (a r i) (a r (i + 1))
  have hδ (r : ℕ) : 0 < δ r := div_pos (sub_pos.mpr hst) (by positivity)
  refine ⟨C, δ, ?_, ?_, ?_, ?_⟩
  · intro r
    refine ⟨fun _ => measurableSet_Ioc, ?_⟩
    intro i j hij u hu v hv
    have hij' : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast (show i.val + 1 ≤ j.val from hij)
    change s + (i.val : ℝ) * δ r < u ∧ u ≤ s + (i.val + 1 : ℕ) * δ r at hu
    change s + (j.val : ℝ) * δ r < v ∧ v ≤ s + (j.val + 1 : ℕ) * δ r at hv
    push_cast at hu hv
    nlinarith only [hu.2, hv.1, mul_le_mul_of_nonneg_right hij' (hδ r).le]
  · intro r u hu
    have ha0 : a r 0 = s := by simp only [a, Nat.cast_zero, zero_mul, add_zero]
    have haN : a r (r + 1) = t := by
      dsimp only [a, δ]
      push_cast
      rw [mul_div_cancel₀ _ (by positivity : (r + 1 : ℝ) ≠ 0)]
      ring
    have h := Ioc_subset_biUnion_Ioc (r + 1) (a r)
    rw [ha0, haN] at h
    obtain ⟨i, hi, hui⟩ := Set.mem_iUnion₂.mp (h hu)
    exact Set.mem_iUnion.mpr ⟨⟨i, Finset.mem_range.mp hi⟩, hui⟩
  · simpa only [δ, Function.comp_def, Nat.cast_add, Nat.cast_one] using
      (tendsto_const_div_atTop_nhds_zero_nat (t - s)).comp (tendsto_add_atTop_nat 1)
  · intro r i u hu v hv
    change s + (i.val : ℝ) * δ r < u ∧ u ≤ s + (i.val + 1 : ℕ) * δ r at hu
    change s + (i.val : ℝ) * δ r < v ∧ v ≤ s + (i.val + 1 : ℕ) * δ r at hv
    push_cast at hu hv
    exact abs_le.mpr ⟨by linarith only [hu.1, hv.2], by linarith only [hu.2, hv.1]⟩

/-- For a test supported on a bounded time interval, the Wick exponential
is the `L²` sum of chronological tensor
integrals with coefficient one. Each term has squared norm
`‖k‖^(2*n)/n!`, different orders are orthogonal, and order zero is one.
The term norms themselves are summable, permitting K14a's Bochner
integration of the series in [BI-6.1]. All `L²` classes are identified by
their literal almost-everywhere formulas. -/
theorem exists_wickExp_chronological_expansion_of_time_support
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
    (s t : ℝ) (hst : s < t)
    (hsupport : ∀ᵐ z ∂((volume : Measure ℝ).prod ν),
      z.1 ∉ Set.Ioc s t → k z = 0) :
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
    exact (wick_tail_majorant ‖k‖).2.1
  have hw := memLp_two_wickExp P W hW k
  let E : Lp ℝ 2 P := hw.toLp (wickExp W k)
  have hE : (E : Ω → ℝ) =ᵐ[P] wickExp W k := hw.coeFn_toLp
  -- Shrinking mesh makes every cell variance small by absolute continuity.
  obtain ⟨C, δ, hC, hcover, hδ, hmesh⟩ := exists_ordered_time_partitions s t hst
  have hcoverage (r : ℕ) : TimeCellsCoverSupport ν (C r) k := by
    filter_upwards [hsupport] with z hz hk
    exact Set.mem_iUnion.mp (hcover r (by_contra fun hn => hk (hz hn)))
  let f (r : ℕ) (i : Fin (r + 1)) := timeCellPart ν (C r i) ((hC r).1 i) k
  obtain ⟨hsum, _, horth, hsmall⟩ := timeCellPart_sum_norm_and_small_provider
    ν k (fun r => r + 1) C hC hcoverage δ hδ hmesh
  have hp := gaussianCellProduct_tendsto_wickExp_of_small_variance P W hW k
    (fun r => r + 1) f hsum horth hsmall
  let B (r : ℕ) : Lp ℝ 2 P := (hp.1 r).toLp (gaussianCellProduct W (f r))
  have hBlim : Tendsto B atTop (𝓝 E) := by
    apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ hp.1 _ hw).2
    exact hp.2.2.congr' (Eventually.of_forall fun r => eLpNorm_sub_comm _ _ 2 P)
  have hfsupport (r : ℕ) (i : Fin (r + 1)) :
      ∀ᵐ z ∂μ, z ∉ C r i ×ˢ Set.univ → f r i z = 0 := by
    filter_upwards [(show MemLp
      ((C r i ×ˢ Set.univ).indicator (fun z => k z)) 2 μ from
      (Lp.memLp k).indicator (((hC r).1 i).prod MeasurableSet.univ)).coeFn_toLp]
      with z hz hn
    exact hz.trans (Set.indicator_of_notMem hn _)
  have hdisj (r : ℕ) : Pairwise (Function.onFun Disjoint
      (fun i : Fin (r + 1) => C r i ×ˢ (Set.univ : Set S))) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro z hi hj
    rcases lt_or_gt_of_ne hij with hij | hji
    · exact (lt_irrefl z.1) ((hC r).2 i j hij z.1 hi.1 z.1 hj.1)
    · exact (lt_irrefl z.1) ((hC r).2 j i hji z.1 hj.1 z.1 hi.1)
  -- Expand each finite Gaussian product by its increasing cell selections.
  choose K hK hBK hKnorm hKorth using fun r =>
    gaussianCellProduct_eq_sum_offDiagonal_provider μ P W hW I hI (r + 1)
      (fun i => C r i ×ˢ Set.univ)
      (fun i => ((hC r).1 i).prod MeasurableSet.univ)
      (hdisj r) (f r) (hfsupport r)
  have hBK' (r : ℕ) : B r = ∑ n ∈ Finset.range (r + 2), I n (K r n) := by
    apply Lp.ext
    filter_upwards [(hp.1 r).coeFn_toLp, hBK r,
      Lp.coeFn_finsetSum (Finset.range (r + 2)) (fun n => I n (K r n))] with ω hb hsumω hcoe
    rw [hb, hsumω, hcoe, Finset.sum_apply]
  -- Dominated convergence identifies every fixed-order limiting kernel.
  have hKv (n : ℕ) : Tendsto (fun r => I n (K r n)) atTop (𝓝 (v n)) := by
    apply (I n).continuous.continuousAt.tendsto.comp
    apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm' (fun r => K r n) (G n)).2
    apply (distinctCellKernel_tendsto_chronological_provider
      ν k (fun r => r + 1) C hC hcoverage δ hδ hmesh n).congr'
    exact Eventually.of_forall fun r =>
      (eLpNorm_congr_ae ((hK r n).sub (hG n))).symm
  have hvorth (n j : ℕ) (hnj : n ≠ j) : inner ℝ (v n) (v j) = 0 :=
    tendsto_nhds_unique ((hKv n).inner (hKv j))
      (tendsto_const_nhds.congr' (Eventually.of_forall fun r => (hKorth r n j hnj).symm))
  have hcross (n : ℕ) : inner ℝ E (v n) = ‖v n‖ ^ 2 := by
    have hr : ∀ᶠ r in atTop, inner ℝ (B r) (I n (K r n)) = ‖I n (K r n)‖ ^ 2 := by
      filter_upwards [eventually_ge_atTop n] with r hr
      rw [hBK', sum_inner, Finset.sum_eq_single n]
      · exact real_inner_self_eq_norm_sq _
      · exact fun j _ hjn => hKorth r j n hjn
      · intro hn
        exact (hn (Finset.mem_range.mpr (by omega))).elim
    exact tendsto_nhds_unique ((hBlim.inner (hKv n)).congr' hr) ((hKv n).norm.pow 2)
  have hEnorm : ‖E‖ ^ 2 = Real.exp (‖k‖ ^ 2) := by
    rw [← real_inner_self_eq_norm_sq, inner_wickExp_of_ae P W hW k k E E hE hE,
      real_inner_self_eq_norm_sq]
  have hvariance : HasSum (fun n => ‖v n‖ ^ 2) (‖E‖ ^ 2) := by
    simp only [v, hIGnorm, hEnorm]
    exact (wick_tail_majorant ‖k‖).1
  have hvsum : HasSum v E := hasSum_of_orthogonal_cross_moments E v hvorth hcross hnormsum hvariance
  -- The empty tensor is sent to the constant one by the off-diagonal rule.
  exact ⟨G, E, hG, hE,
    offDiagonal_integral_chronological_zero ν P W hW (I 0) (hI 0) k (G 0) (hG 0),
    hIGnorm, hvorth, hnormsum, hvsum⟩

end GaussianAnalysis

end
