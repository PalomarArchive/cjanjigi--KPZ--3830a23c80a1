module

public import GaussianAnalysis.Frozen.BI.A6aTimeCellProducts.GaussianCellProduct

public import GaussianAnalysis.MultipleIntegral.TimeCellProductsAux

@[expose] public section

/-!
# Products on distinct time cells

Finite Gaussian product calculations and general chaos isometries used
in [BI-6.1]. Definitions retain order zero and the full-product-space
normalization of the off-diagonal multiple Wiener integral.
-/

namespace GaussianAnalysis

open MeasureTheory Filter
open scoped ENNReal Topology Classical

variable {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace Ω]

/-- Pythagoras for a finite orthogonal family, used in the variance
subtraction of the Wick product in [BI-6.1]. -/
theorem norm_sum_sq_of_pairwise_inner_eq_zero {ι : Type*} [Fintype ι] (f : ι → H) (hf : Pairwise (fun i j => inner ℝ (f i) (f j) = 0)) : ‖∑ i, f i‖ ^ 2 = ∑ i, ‖f i‖ ^ 2 := by
  classical
  rw [← real_inner_self_eq_norm_sq, inner_sum]; simp_rw [sum_inner]; apply Finset.sum_congr rfl; intro i _; rw [Finset.sum_eq_single i]
  · exact real_inner_self_eq_norm_sq _
  · intro j _ hji; exact hf hji
  · simp only [Finset.mem_univ, not_true_eq_false, false_implies]

/-- Wick exponentials factor over finite orthogonal sums, with the empty
sum retained, as in [BI-6.1]. -/
theorem wickExp_sum_ae_eq_prod {P : Measure Ω} {W : H → Ω → ℝ} (hW : IsIsonormalProcess P W) (m : ℕ) (f : Fin m → H) (hf : Pairwise (fun i j => inner ℝ (f i) (f j) = 0)) :
    wickExp W (∑ i, f i) =ᵐ[P] fun ω => ∏ i, wickExp W (f i) ω := by
  have hsum := hW.sum_ae Finset.univ (fun _ => (1 : ℝ)) f; simp only [one_smul, one_mul] at hsum; filter_upwards [hsum] with ω hω
  simp only [wickExp, hω, norm_sum_sq_of_pairwise_inner_eq_zero f hf, ← Real.exp_sum]; rw [Finset.sum_sub_distrib, Finset.sum_div]

/-- On ordered time cells the distinct-cell kernel is supported on
strictly increasing times. Thus its integral uses the chronological
normalization in [BI-6.1], without an extra factorial. -/
theorem distinctCellKernel_chronological_provider
    {S : Type*} [MeasurableSpace S] (ν : Measure S) [SigmaFinite ν]
    (m n : ℕ) (C : Fin m → Set ℝ) (hC : IsOrderedTimeCells C)
    (f : Fin m → Lp ℝ 2 ((volume : Measure ℝ).prod ν))
    (hf : ∀ i, ∀ᵐ z ∂((volume : Measure ℝ).prod ν), z.1 ∉ C i → f i z = 0) :
    ∀ᵐ z ∂(Measure.pi (fun _ : Fin n => (volume : Measure ℝ).prod ν)), ¬ StrictMono (fun i => (z i).1) → distinctCellKernel (fun i => (f i : (ℝ × S) → ℝ)) n z = 0 := by
  classical
  -- Pull the finitely many support identities to all coordinates of the product space.
  have hall : ∀ᵐ z ∂Measure.pi (fun _ : Fin n => (volume : Measure ℝ).prod ν), ∀ i : Fin m, ∀ j : Fin n, (z j).1 ∉ C i → f i (z j) = 0 := by
    apply ae_all_iff.mpr; intro i; apply ae_all_iff.mpr; intro j; exact (Measure.quasiMeasurePreserving_eval (fun _ : Fin n => (volume : Measure ℝ).prod ν) j).ae (hf i)
  filter_upwards [hall] with z hz hn; unfold distinctCellKernel; apply Finset.sum_eq_zero; intro a ha; have hmono : StrictMono a := (Finset.mem_filter.mp ha).2; unfold tensorKernel
  -- A nonzero summand would force every selected point into its ordered cell.
  by_contra hp; have hcells : ∀ j, (z j).1 ∈ C (a j) := by
    intro j; by_contra hj; exact hp (Finset.prod_eq_zero (Finset.mem_univ j) (hz (a j) j hj))
  apply hn; intro i j hij; exact hC.2 (a i) (a j) (hmono hij) _ (hcells i) _ (hcells j)

/-- Orthogonal isonormal coordinates give the exact second moment and
Wick cross moment of the finite cell product. Their difference has the
exact squared `L²` error used in [BI-6.1]. Every displayed expectation has
its integrability assertion; empty products are covered. -/
theorem gaussianCellProduct_moments_and_error_provider
    {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [MeasurableSpace Ω] (P : Measure Ω) (W : H → Ω → ℝ)
    (hW : IsIsonormalProcess P W) (m : ℕ) (f : Fin m → H)
    (hf : Pairwise (fun i j => inner ℝ (f i) (f j) = 0)) :
    MemLp (gaussianCellProduct W f) 2 P ∧
    MemLp (fun ω => wickExp W (∑ i, f i) ω - gaussianCellProduct W f ω) 2 P ∧
    Integrable (fun ω => gaussianCellProduct W f ω ^ 2) P ∧
    Integrable (fun ω => wickExp W (∑ i, f i) ω * gaussianCellProduct W f ω) P ∧
    Integrable (fun ω =>
      (wickExp W (∑ i, f i) ω - gaussianCellProduct W f ω) ^ 2) P ∧
    (∫ ω, gaussianCellProduct W f ω ^ 2 ∂P) = ∏ i, (1 + ‖f i‖ ^ 2) ∧
    (∫ ω, wickExp W (∑ i, f i) ω * gaussianCellProduct W f ω ∂P) = ∏ i, (1 + ‖f i‖ ^ 2) ∧
    (∫ ω, (wickExp W (∑ i, f i) ω - gaussianCellProduct W f ω) ^ 2 ∂P) = Real.exp (‖∑ i, f i‖ ^ 2) - ∏ i, (1 + ‖f i‖ ^ 2) := by
  have : IsProbabilityMeasure P := hW.2.1.isProbabilityMeasure
  -- Gaussian coordinates have all finite moments, so the cell product is in L².
  have hmom (i : Fin m) (p : ℝ≥0∞) (hp : p ≠ ∞) : MemLp (fun ω => 1 + W (f i) ω) p P := (memLp_const (1 : ℝ)).add ((hW.2.1.hasGaussianLaw_eval (f i)).memLp hp)
  have hprod : MemLp (gaussianCellProduct W f) 2 P := memLp_prod_of_all_moments Finset.univ _ (fun i _ p hp => hmom i p hp) ENNReal.ofNat_ne_top
  have hwick := memLp_two_wickExp P W hW (∑ i, f i); have hdiff := hwick.sub hprod; have hsq := hprod.integrable_sq; have hcross := hwick.integrable_mul hprod
  have hdiffsq := hdiff.integrable_sq; have hind := hW.iIndepFun_orthogonal f hf
  -- The scalar second moment is 1 plus the cell variance.
  have hscalar (i : Fin m) : (∫ ω, (1 + W (f i) ω) ^ 2 ∂P) = 1 + ‖f i‖ ^ 2 := by
    have heq : (fun ω => (1 + W (f i) ω) ^ 2) = fun ω => (1 : ℝ) + 2 * W (f i) ω + W (f i) ω * W (f i) ω := by funext ω; ring
    rw [heq, integral_add (f := fun ω => 1 + 2 * W (f i) ω) (g := fun ω => W (f i) ω * W (f i) ω) ((integrable_const 1).add ((hW.2.2.1 (f i)).1.const_mul 2))
      (hW.2.2.2.2 (f i) (f i)).1, integral_add (integrable_const 1) ((hW.2.2.1 _).1.const_mul 2),
      integral_const, integral_const_mul, (hW.2.2.1 _).2,
      (hW.2.2.2.2 _ _).2, real_inner_self_eq_norm_sq]
    simp only [probReal_univ, smul_eq_mul, one_mul, mul_zero, add_zero]
  have hsecond : (∫ ω, gaussianCellProduct W f ω ^ 2 ∂P) = ∏ i, (1 + ‖f i‖ ^ 2) := by
    simp only [gaussianCellProduct, ← Finset.prod_pow]; rw [hind.integral_fun_prod_comp (f := fun _ x => (1 + x) ^ 2) (fun i => (hW.1 (f i)).aemeasurable)
      (fun _ => (by fun_prop : Continuous (fun x : ℝ => (1 + x) ^ 2)).aestronglyMeasurable)]
    simp_rw [hscalar]
  -- Each Wick factor paired with its affine cell factor has the same moment.
  have htilt (i : Fin m) : (∫ ω, wickExp W (f i) ω * (1 + W (f i) ω) ∂P) = 1 + ‖f i‖ ^ 2 := by
    have hw := integral_wickExp_rpow_provider P W hW (f i) 1; simp only [Real.rpow_one, one_pow, sub_self, zero_mul, zero_div, Real.exp_zero] at hw
    have hc := integral_isonormal_mul_wickExp_self P W hW (f i); simp_rw [mul_add, mul_one]; rw [integral_add hw.1 (by simpa only [mul_comm] using hc.1), hw.2]; congr 1
    simpa only [mul_comm] using hc.2
  have hcrossval : (∫ ω, wickExp W (∑ i, f i) ω * gaussianCellProduct W f ω ∂P) = ∏ i, (1 + ‖f i‖ ^ 2) := by
    have hfactor := wickExp_sum_ae_eq_prod hW m f hf
    have heq : (fun ω => wickExp W (∑ i, f i) ω * gaussianCellProduct W f ω) =ᵐ[P] fun ω => ∏ i, Real.exp (W (f i) ω - ‖f i‖ ^ 2 / 2) * (1 + W (f i) ω) := by
      filter_upwards [hfactor] with ω hω; rw [hω, gaussianCellProduct, ← Finset.prod_mul_distrib]; rfl
    rw [integral_congr_ae heq, hind.integral_fun_prod_comp (f := fun i x => Real.exp (x - ‖f i‖ ^ 2 / 2) * (1 + x)) (fun i => (hW.1 (f i)).aemeasurable)
        (fun _ => (by fun_prop : Continuous (fun x : ℝ =>
          Real.exp (x - ‖f _‖ ^ 2 / 2) * (1 + x))).aestronglyMeasurable)]
    exact Finset.prod_congr rfl fun i _ => htilt i
  refine ⟨hprod, hdiff, hsq, hcross, hdiffsq, hsecond, hcrossval, ?_⟩
  -- Expand the squared difference using the three integrable second moments.
  have hwsq := integral_wickExp_rpow_provider P W hW (∑ i, f i) 2; simp only [Real.rpow_two] at hwsq
  have heq : (fun ω => (wickExp W (∑ i, f i) ω - gaussianCellProduct W f ω) ^ 2) = fun ω => wickExp W (∑ i, f i) ω ^ 2 + gaussianCellProduct W f ω ^ 2 -
        2 * (wickExp W (∑ i, f i) ω * gaussianCellProduct W f ω) := by
    funext ω; ring
  rw [heq, integral_sub (f := fun ω => wickExp W (∑ i, f i) ω ^ 2 + gaussianCellProduct W f ω ^ 2) (g := fun ω => 2 * (wickExp W (∑ i, f i) ω * gaussianCellProduct W f ω))
      (hwsq.1.add hsq) (hcross.const_mul 2),
    integral_add hwsq.1 hsq, integral_const_mul, hsecond, hcrossval, hwsq.2]
  norm_num; ring

/-- Different chaos orders are orthogonal for every pair of kernels on
an atomless base measure. This includes order zero, as required for the
chronological Wick expansion in [BI-6.1]. -/
theorem inner_offDiagonal_eq_zero_of_ne
    {T Ω : Type*} [MeasurableSpace T] [MeasurableSpace Ω]
    (μ : Measure T) [SigmaFinite μ]
    (hμ : ∀ s, MeasurableSet s → 0 < μ s → ∃ t ⊆ s, MeasurableSet t ∧ 0 < μ t ∧ μ t < μ s)
    (P : Measure Ω) (W : Lp ℝ 2 μ → Ω → ℝ) (hW : IsIsonormalProcess P W)
    (k l : ℕ) (hkl : k ≠ l)
    (I : Lp ℝ 2 (Measure.pi (fun _ : Fin k => μ)) →L[ℝ] Lp ℝ 2 P)
    (J : Lp ℝ 2 (Measure.pi (fun _ : Fin l => μ)) →L[ℝ] Lp ℝ 2 P)
    (hI : IsOffDiagonalMultipleWienerIntegral μ P W k I)
    (hJ : IsOffDiagonalMultipleWienerIntegral μ P W l J)
    (f : Lp ℝ 2 (Measure.pi (fun _ : Fin k => μ)))
    (g : Lp ℝ 2 (Measure.pi (fun _ : Fin l => μ))) : inner ℝ (I f) (J g) = 0 := by
  let D (n : ℕ) : Set (Lp ℝ 2 (Measure.pi (fun _ : Fin n => μ))) :=
    {g | ∃ (A : Fin n → Set T) (hA : ∀ i, MeasurableSet (A i)) (_ : ∀ i, μ (A i) ≠ ∞) (hAp : Measure.pi (fun _ : Fin n => μ) (Set.univ.pi A) ≠ ∞),
      Pairwise (Function.onFun Disjoint A) ∧
      g = indicatorConstLp 2 (MeasurableSet.univ_pi hA) hAp (1 : ℝ)}
  have hd (n : ℕ) : Dense (Submodule.span ℝ (D n) : Set (Lp ℝ 2 (Measure.pi (fun _ : Fin n => μ)))) := dense_span_offDiagonal_indicator μ hμ n
  -- On disjoint boxes, refine into independent common cells.
  have hbox : ∀ u ∈ D k, ∀ v ∈ D l, inner ℝ (I u) (J v) = 0 := by
    rintro u ⟨A, hA, hAf, hAp, hdA, rfl⟩ v ⟨B, hB, hBf, hBp, hdB, rfl⟩; rw [L2.inner_def]
    have heq : (fun ω => inner ℝ (I (indicatorConstLp 2 (MeasurableSet.univ_pi hA) hAp (1 : ℝ)) ω) (J (indicatorConstLp 2 (MeasurableSet.univ_pi hB) hBp (1 : ℝ)) ω)) =ᵐ[P]
        fun ω => (∏ i, W (indicatorConstLp 2 (hA i) (hAf i) (1 : ℝ)) ω) * (∏ j, W (indicatorConstLp 2 (hB j) (hBf j) (1 : ℝ)) ω) := by
      filter_upwards [hI A hA hAf hAp hdA, hJ B hB hBf hBp hdB] with ω hω hω'; rw [hω, hω', real_inner_comm, RCLike.inner_apply, conj_trivial]
    rw [integral_congr_ae heq]; exact (integral_offDiagonal_products_eq_zero_of_ne μ P W hW k l hkl A B hA hB hAf hBf hdA hdB).2
  -- Extend in each kernel by continuity of the scalar inner-product functional.
  have hfirst (u) (hu : u ∈ D k) : ∀ v, inner ℝ (I u) (J v) = 0 := by
    have heq : (innerSL ℝ (I u)).comp J = 0 := ContinuousLinearMap.ext_on (hd l) fun v hv => hbox u hu v hv; intro v; exact congrArg (fun F => F v) heq
  have heq : (innerSL ℝ (J g)).comp I = 0 := ContinuousLinearMap.ext_on (hd k) fun u hu => by
      simpa only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, real_inner_comm, zero_apply] using hfirst u hu g
  simpa only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, real_inner_comm, zero_apply] using congrArg (fun F => F f) heq

/-- Ordered cells covering the support give an exact orthogonal
decomposition of a test. If their mesh tends to zero, the largest cell
variance tends to zero, in the uniform-in-cell form needed in [BI-6.1]. -/
theorem timeCellPart_sum_norm_and_small_provider
    {S : Type*} [MeasurableSpace S] (ν : Measure S) [SigmaFinite ν]
    (k : Lp ℝ 2 ((volume : Measure ℝ).prod ν))
    (m : ℕ → ℕ) (C : (r : ℕ) → Fin (m r) → Set ℝ)
    (hC : ∀ r, IsOrderedTimeCells (C r))
    (hcover : ∀ r, TimeCellsCoverSupport ν (C r) k)
    (δ : ℕ → ℝ) (hδ : Tendsto δ atTop (𝓝 0))
    (hmesh : ∀ r, TimeCellMeshLE (C r) (δ r)) :
    (∀ r, (∑ i, timeCellPart ν (C r i) ((hC r).1 i) k) = k) ∧
    (∀ r, (∑ i, ‖timeCellPart ν (C r i) ((hC r).1 i) k‖ ^ 2) = ‖k‖ ^ 2) ∧
    (∀ r, Pairwise (fun i j => inner ℝ (timeCellPart ν (C r i) ((hC r).1 i) k) (timeCellPart ν (C r j) ((hC r).1 j) k) = 0)) ∧
    ∀ η : ℝ, 0 < η → ∀ᶠ r in atTop, ∀ i, ‖timeCellPart ν (C r i) ((hC r).1 i) k‖ ^ 2 < η := by
  classical
  let μ := (volume : Measure ℝ).prod ν
  have hpart (r : ℕ) (i : Fin (m r)) : (timeCellPart ν (C r i) ((hC r).1 i) k : (ℝ × S) → ℝ) =ᵐ[μ] (C r i ×ˢ Set.univ).indicator (fun z => k z) := MemLp.coeFn_toLp _
  have hdisj (r : ℕ) : Pairwise (Function.onFun Disjoint (C r)) := by
    intro i j hij; apply Set.disjoint_left.mpr; intro t hi hj; rcases lt_or_gt_of_ne hij with hij | hji
    · exact (lt_irrefl t) ((hC r).2 i j hij t hi t hj)
    · exact (lt_irrefl t) ((hC r).2 j i hji t hj t hi)
  -- Ordered cells have disjoint supports, hence orthogonal restrictions.
  have horth (r : ℕ) : Pairwise (fun i j => inner ℝ (timeCellPart ν (C r i) ((hC r).1 i) k) (timeCellPart ν (C r j) ((hC r).1 j) k) = 0) := by
    intro i j hij; rw [L2.inner_def]; apply integral_eq_zero_of_ae; filter_upwards [hpart r i, hpart r j] with z hi hj; rw [hi, hj]; by_cases hz : z.1 ∈ C r i
    · have hzj : z.1 ∉ C r j := fun hj => Set.disjoint_left.mp (hdisj r hij) hz hj
      simp only [Set.mem_prod, Set.mem_univ, and_true, hzj, not_false_eq_true, Set.indicator_of_notMem, inner_zero_right, Pi.zero_apply]
    · simp only [Set.mem_prod, Set.mem_univ, and_true, hz, not_false_eq_true, Set.indicator_of_notMem, inner_zero_left, Pi.zero_apply]
  -- Coverage supplies the unique nonzero summand at almost every point.
  have hsum (r : ℕ) : (∑ i, timeCellPart ν (C r i) ((hC r).1 i) k) = k := by
    apply Lp.ext; filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun i => timeCellPart ν (C r i) ((hC r).1 i) k), ae_all_iff.mpr (hpart r), hcover r] with z hz hp hc
    rw [hz, Finset.sum_apply]; simp_rw [hp]; by_cases hk : k z = 0
    · simp only [Set.indicator_apply, hk, ite_self, Finset.sum_const_zero]
    · obtain ⟨i, hi⟩ := hc hk; rw [Finset.sum_eq_single i]
      · exact Set.indicator_of_mem (show z ∈ C r i ×ˢ Set.univ from ⟨hi, Set.mem_univ _⟩) _
      · intro j _ hji; apply Set.indicator_of_notMem; intro hj; exact Set.disjoint_left.mp (hdisj r hji) hj.1 hi
      · simp only [Finset.mem_univ, not_true_eq_false, false_implies]
  have hnormsum (r : ℕ) : (∑ i, ‖timeCellPart ν (C r i) ((hC r).1 i) k‖ ^ 2) = ‖k‖ ^ 2 := by rw [← norm_sum_sq_of_pairwise_inner_eq_zero _ (horth r), hsum r]
  refine ⟨hsum, hnormsum, horth, ?_⟩
  -- Fubini gives an integrable time marginal of the squared test.
  have hsq : Integrable (fun z => k z ^ 2) μ := (Lp.memLp k).integrable_sq; let F : ℝ → ℝ := fun t => ∫ x, k (t, x) ^ 2 ∂ν
  have hF : Integrable F (volume : Measure ℝ) := hsq.integral_prod_left; have hnorm (r : ℕ) (i : Fin (m r)) : ‖timeCellPart ν (C r i) ((hC r).1 i) k‖ ^ 2 = ∫ t in C r i, F t := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    calc
      _ = ∫ z, (C r i ×ˢ Set.univ).indicator (fun z => k z ^ 2) z ∂μ := by
        apply integral_congr_ae; filter_upwards [hpart r i] with z hz; rw [hz]; by_cases hz' : z ∈ C r i ×ˢ Set.univ
        · simp only [Set.indicator_of_mem hz', real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
        · simp only [Set.indicator_of_notMem hz', inner_zero_left]
      _ = ∫ t, (C r i).indicator F t := by
        rw [integral_prod _ (hsq.indicator (((hC r).1 i).prod MeasurableSet.univ))]; apply integral_congr_ae; exact ae_of_all _ fun t => by
          by_cases ht : t ∈ C r i
          · simp only [Set.mem_prod, Set.mem_univ, and_true, ht, Set.indicator_of_mem, F]
          · simp only [Set.mem_prod, Set.mem_univ, and_true, ht, Set.indicator_apply, ↓reduceIte, integral_zero]
      _ = _ := integral_indicator ((hC r).1 i)
  intro η hη; obtain ⟨ε, hε, hsmall⟩ := (memLp_one_iff_integrable.mpr hF).eLpNorm_indicator_le (by norm_num : (1 : ℝ≥0∞) ≤ 1)
    ENNReal.one_ne_top (by exact ENNReal.ofReal_pos.mpr (half_pos hη) : 0 < ENNReal.ofReal (η / 2))
  have hlim : Tendsto (fun r => ENNReal.ofReal (2 * δ r)) atTop (𝓝 0) := by
    have hr : Tendsto (fun r => 2 * δ r) atTop (𝓝 (0 : ℝ)) := by simpa only [mul_zero] using hδ.const_mul 2
    simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hr
  filter_upwards [hlim.eventually (gt_mem_nhds hε)] with r hr; intro i; rw [hnorm r i]
  -- A cell with mesh δ lies in an interval of length 2δ.
  have hmeasure : (volume : Measure ℝ) (C r i) ≤ ε := by
    rcases (C r i).eq_empty_or_nonempty with he | ⟨u, hu⟩
    · simp only [he, measure_empty, zero_le]
    · have hsub : C r i ⊆ Set.Icc (u - δ r) (u + δ r) := by
        intro v hv; obtain ⟨ha, hb⟩ := abs_le.mp (hmesh r i v hv u hu); constructor <;> linarith only [ha, hb]
      apply (measure_mono hsub).trans; rw [Real.volume_Icc]; have heq : u + δ r - (u - δ r) = 2 * δ r := by ring
      rw [heq]; exact hr.le
  have hbound := hsmall (C r i) ((hC r).1 i) hmeasure; have habs : ENNReal.ofReal |∫ t in C r i, F t| ≤ ENNReal.ofReal (η / 2) := by
    calc
      _ ≤ ∫⁻ t, ‖(C r i).indicator F t‖ₑ := by
        rw [← integral_indicator ((hC r).1 i)]; simpa only [Real.enorm_eq_ofReal_abs] using enorm_integral_le_lintegral_enorm (μ := (volume : Measure ℝ)) ((C r i).indicator F)
      _ = eLpNorm ((C r i).indicator F) 1 (volume : Measure ℝ) := (eLpNorm_one_eq_lintegral_enorm (hF.indicator ((hC r).1 i)).aestronglyMeasurable).symm
      _ ≤ _ := hbound
  have hreal : |∫ t in C r i, F t| ≤ η / 2 := (ENNReal.ofReal_le_ofReal_iff (half_pos hη).le).mp habs; exact (le_abs_self _).trans_lt (hreal.trans_lt (half_lt_self hη))

private theorem inner_selected_products
    {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace Ω]
    (P : Measure Ω) (W : H → Ω → ℝ) (hW : IsIsonormalProcess P W)
    (m : ℕ) (f : Fin m → H) (hf : Pairwise (fun i j => inner ℝ (f i) (f j) = 0))
    (n j : ℕ) (a : Fin n → Fin m) (b : Fin j → Fin m)
    (ha : Function.Injective a) (hb : Function.Injective b)
    (X Y : Lp ℝ 2 P)
    (hX : (X : Ω → ℝ) =ᵐ[P] fun ω => ∏ i, W (f (a i)) ω)
    (hY : (Y : Ω → ℝ) =ᵐ[P] fun ω => ∏ i, W (f (b i)) ω) :
    inner ℝ X Y = if Finset.univ.image a = Finset.univ.image b then ∏ i, ‖f (a i)‖ ^ 2 else 0 := by
  classical
  rw [L2.inner_def]; have heq : (fun ω => inner ℝ (X ω) (Y ω)) =ᵐ[P] fun ω =>
      (∏ i ∈ Finset.univ.image a, W (f i) ω) * (∏ i ∈ Finset.univ.image b, W (f i) ω) := by
    filter_upwards [hX, hY] with ω hx hy
    rw [hx, hy, real_inner_comm, RCLike.inner_apply, conj_trivial, Finset.prod_image (fun i _ i' _ h => ha h), Finset.prod_image (fun i _ i' _ h => hb h)]
  rw [integral_congr_ae heq, (integral_prod_mul_prod_isonormal_orthogonal P W hW f hf _ _).2]; split_ifs
  · rw [Finset.prod_image (fun i _ i' _ h => ha h)]
  · rfl

private theorem selection_product_expansion (m : ℕ) (x : Fin m → ℝ) : (∏ i, (1 + x i)) = ∑ n ∈ Finset.range (m + 1),
      ∑ a ∈ (Finset.univ : Finset (Fin n → Fin m)).filter StrictMono, ∏ i, x (a i) := by
  classical
  rw [Finset.prod_one_add, ← Fin.sum_univ_eq_sum_range]
  rw [Finset.sum_sigma' (Finset.univ : Finset (Fin (m + 1))) (fun n => (Finset.univ : Finset (Fin n.val → Fin m)).filter StrictMono) (fun _ a => ∏ i, x (a i))]
  symm
  apply Finset.sum_bij (fun p _ => Finset.univ.image p.2)
  · intro p hp; exact Finset.mem_powerset.mpr (Finset.subset_univ _)
  · intro a ha b hb hab
    have hma : StrictMono a.2 := (Finset.mem_filter.mp (Finset.mem_sigma.mp ha).2).2; have hmb : StrictMono b.2 := (Finset.mem_filter.mp (Finset.mem_sigma.mp hb).2).2
    have hc : a.1 = b.1 := by
      apply Fin.ext; have hh := congrArg Finset.card hab
      simpa only [Finset.card_image_of_injective _ hma.injective, Finset.card_image_of_injective _ hmb.injective, Finset.card_univ, Fintype.card_fin] using hh
    obtain ⟨a, f⟩ := a; obtain ⟨b, g⟩ := b; dsimp only at hc; subst b; congr 1; apply (hma.range_inj_of_wellFoundedLT hmb).mp
    simpa only [Finset.coe_image, Finset.coe_univ, Set.image_univ] using congrArg (fun s : Finset (Fin m) => (s : Set (Fin m))) hab
  · intro s hs; let n : Fin (m + 1) := ⟨s.card, Nat.lt_succ_of_le (by simpa only [Finset.card_univ, Fintype.card_fin] using Finset.card_le_card (Finset.subset_univ s))⟩
    refine ⟨⟨n, s.orderEmbOfFin rfl⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and]; exact (s.orderEmbOfFin rfl).strictMono
    · exact s.image_orderEmbOfFin_univ rfl
  · intro p hp; have hmono : StrictMono p.2 := (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2).2; exact (Finset.prod_image (fun i _ j _ hij => hmono.injective hij)).symm

/-- Expanding the finite Gaussian product by increasing cell indices
identifies its degree `n` term with the off-diagonal integral of the
distinct-cell kernel. Different degrees are orthogonal; the squared norm
in degree `n` is the elementary symmetric sum of the cell variances.
This includes the constant term and the zero kernels in degrees greater
than the number of cells ([BI-6.1]). -/
theorem gaussianCellProduct_eq_sum_offDiagonal_provider
    {T Ω : Type*} [MeasurableSpace T] [MeasurableSpace Ω]
    (μ : Measure T) [SigmaFinite μ] (P : Measure Ω)
    (W : Lp ℝ 2 μ → Ω → ℝ) (hW : IsIsonormalProcess P W)
    (I : (n : ℕ) → Lp ℝ 2 (Measure.pi (fun _ : Fin n => μ)) →L[ℝ] Lp ℝ 2 P)
    (hI : ∀ n, IsOffDiagonalMultipleWienerIntegral μ P W n (I n))
    (m : ℕ) (A : Fin m → Set T) (hA : ∀ i, MeasurableSet (A i))
    (hdisj : Pairwise (Function.onFun Disjoint A))
    (f : Fin m → Lp ℝ 2 μ)
    (hf : ∀ i, ∀ᵐ z ∂μ, z ∉ A i → f i z = 0) :
    ∃ K : (n : ℕ) → Lp ℝ 2 (Measure.pi (fun _ : Fin n => μ)), (∀ n, (K n : (Fin n → T) → ℝ) =ᵐ[Measure.pi (fun _ : Fin n => μ)] distinctCellKernel (fun i => (f i : T → ℝ)) n) ∧
      gaussianCellProduct W f =ᵐ[P] (fun ω => ∑ n ∈ Finset.range (m + 1), (I n (K n) : Ω → ℝ) ω) ∧
      (∀ n, ‖I n (K n)‖ ^ 2 = ∑ a ∈ (Finset.univ : Finset (Fin n → Fin m)).filter StrictMono, ∏ i, ‖f (a i)‖ ^ 2) ∧
      (∀ n j, n ≠ j → inner ℝ (I n (K n)) (I j (K j)) = 0) := by
  classical
  let sel (n : ℕ) := (Finset.univ : Finset (Fin n → Fin m)).filter StrictMono; let K (n : ℕ) := ∑ a ∈ sel n, tensorLp μ n (fun i => f (a i))
  have horth : Pairwise (fun i j => inner ℝ (f i) (f j) = 0) := by
    intro i j hij; rw [L2.inner_def]; apply integral_eq_zero_of_ae; filter_upwards [hf i, hf j] with t hi hj; by_cases ht : t ∈ A i
    · have htj : t ∉ A j := fun hj => Set.disjoint_left.mp (hdisj hij) ht hj; rw [hj htj, inner_zero_right]; rfl
    · rw [hi ht, inner_zero_left]; rfl
  -- Identify every increasing distinct-cell product by the supported-tensor rule.
  have hterm (n : ℕ) (a : Fin n → Fin m) (ha : a ∈ sel n) : (I n (tensorLp μ n (fun i => f (a i))) : Ω → ℝ) =ᵐ[P] fun ω => ∏ i, W (f (a i)) ω := by
    have hmono := (Finset.mem_filter.mp ha).2
    obtain ⟨_, F, hF, hIF, _⟩ := offDiagonal_integral_tensorKernel_provider μ P W hW n (I n) (hI n) (fun i => A (a i)) (fun i => hA (a i))
      (fun i j hij => hdisj (fun he => hij (hmono.injective he)))
      (fun i => f (a i)) (fun i => hf (a i))
    have heq : F = tensorLp μ n (fun i => f (a i)) := Lp.ext (hF.trans (tensorLp_spec μ n (fun i => f (a i))).1.symm)
    rwa [heq] at hIF
  have hK (n : ℕ) : (K n : (Fin n → T) → ℝ) =ᵐ[Measure.pi (fun _ : Fin n => μ)] distinctCellKernel (fun i => (f i : T → ℝ)) n := by
    filter_upwards [Lp.coeFn_finsetSum (sel n) (fun a => tensorLp μ n (fun i => f (a i))), ae_all_iff.mpr (fun a : Fin n → Fin m => (tensorLp_spec μ n (fun i => f (a i))).1)]
      with z hz ha
    rw [hz, Finset.sum_apply]; exact Finset.sum_congr rfl fun a _ => ha a
  have hpoint (n : ℕ) : (I n (K n) : Ω → ℝ) =ᵐ[P] fun ω => ∑ a ∈ sel n, ∏ i, W (f (a i)) ω := by
    have hall : ∀ᵐ ω ∂P, ∀ a ∈ sel n, I n (tensorLp μ n (fun i => f (a i))) ω = ∏ i, W (f (a i)) ω := by
      apply ae_all_iff.mpr; intro a; exact (ae_all_iff.mpr fun ha => hterm n a ha)
    change (I n (∑ a ∈ sel n, tensorLp μ n (fun i => f (a i))) : Ω → ℝ) =ᵐ[P] _; rw [map_sum]
    filter_upwards [Lp.coeFn_finsetSum (sel n) (fun a => I n (tensorLp μ n (fun i => f (a i)))), hall] with ω hω ha; rw [hω, Finset.sum_apply]
    exact Finset.sum_congr rfl fun a ha' => ha a ha'
  have himage (n : ℕ) (a b : Fin n → Fin m) (ha : StrictMono a) (hb : StrictMono b) (heq : Finset.univ.image a = Finset.univ.image b) : a = b := by
    apply (ha.range_inj_of_wellFoundedLT hb).mp; simpa only [Finset.coe_image, Finset.coe_univ, Set.image_univ] using congrArg (fun s : Finset (Fin m) => (s : Set (Fin m))) heq
  refine ⟨K, hK, ?_, ?_, ?_⟩
  · filter_upwards [ae_all_iff.mpr hpoint] with ω hω; simp_rw [hω]; exact selection_product_expansion m (fun i => W (f i) ω)
  · intro n; change ‖I n (∑ a ∈ sel n, tensorLp μ n (fun i => f (a i)))‖ ^ 2 = _; rw [map_sum, ← real_inner_self_eq_norm_sq, sum_inner]; apply Finset.sum_congr rfl; intro a ha
    rw [inner_sum, Finset.sum_eq_single a]
    · rw [inner_selected_products P W hW m f horth n n a a (Finset.mem_filter.mp ha).2.injective (Finset.mem_filter.mp ha).2.injective
        _ _ (hterm n a ha) (hterm n a ha), ite_eq_left rfl]
    · intro b hb hba
      rw [inner_selected_products P W hW m f horth n n a b (Finset.mem_filter.mp ha).2.injective (Finset.mem_filter.mp hb).2.injective _ _ (hterm n a ha) (hterm n b hb)]
      exact ite_eq_right (fun he => hba (himage n a b (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2 he).symm)
    · exact fun h => (h ha).elim
  · intro n j hnj; change inner ℝ (I n (∑ a ∈ sel n, tensorLp μ n (fun i => f (a i)))) (I j (∑ b ∈ sel j, tensorLp μ j (fun i => f (b i)))) = 0; rw [map_sum, map_sum, sum_inner]
    apply Finset.sum_eq_zero; intro a ha; rw [inner_sum]; apply Finset.sum_eq_zero; intro b hb; have hma := (Finset.mem_filter.mp ha).2; have hmb := (Finset.mem_filter.mp hb).2
    rw [inner_selected_products P W hW m f horth n j a b hma.injective hmb.injective _ _ (hterm n a ha) (hterm j b hb)]; apply ite_eq_right; intro heq; apply hnj
    have hc := congrArg Finset.card heq
    simpa only [Finset.card_image_of_injective _ hma.injective, Finset.card_image_of_injective _ hmb.injective, Finset.card_univ, Fintype.card_fin] using hc

private theorem distinctCellKernel_indicator_formula
    {S : Type*} (m n : ℕ) (C : Fin m → Set ℝ) (hC : IsOrderedTimeCells C)
    (k : (ℝ × S) → ℝ) (z : Fin n → ℝ × S) :
    distinctCellKernel (fun i => (C i ×ˢ Set.univ).indicator k) n z = if ∃ a : Fin n → Fin m, StrictMono a ∧ ∀ i, (z i).1 ∈ C (a i) then ∏ i, k (z i) else 0 := by
  classical
  have hdisj : Pairwise (Function.onFun Disjoint C) := by
    intro i j hij; apply Set.disjoint_left.mpr; intro t hi hj; rcases lt_or_gt_of_ne hij with hij | hji
    · exact (lt_irrefl t) (hC.2 i j hij t hi t hj)
    · exact (lt_irrefl t) (hC.2 j i hji t hj t hi)
  have hterm (a : Fin n → Fin m) : tensorKernel (fun i => (C (a i) ×ˢ Set.univ).indicator k) z = if ∀ i, (z i).1 ∈ C (a i) then ∏ i, k (z i) else 0 := by
    unfold tensorKernel; by_cases h : ∀ i, (z i).1 ∈ C (a i)
    · rw [ite_eq_left h]; exact Finset.prod_congr rfl fun i _ => Set.indicator_of_mem (show z i ∈ C (a i) ×ˢ Set.univ from ⟨h i, Set.mem_univ _⟩) _
    · rw [ite_eq_right h]; obtain ⟨i, hi⟩ := not_forall.mp h; exact Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem (fun h => hi h.1) _)
  unfold distinctCellKernel; by_cases h : ∃ a : Fin n → Fin m, StrictMono a ∧ ∀ i, (z i).1 ∈ C (a i)
  · rw [ite_eq_left h]; obtain ⟨a, ha, hz⟩ := h; rw [Finset.sum_eq_single a, hterm, ite_eq_left hz]
    · intro b _ hba; rw [hterm]; apply ite_eq_right; intro hb; apply hba; funext i; by_contra hne; exact Set.disjoint_left.mp (hdisj hne) (hb i) (hz i)
    · intro hnot; exact (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩)).elim
  · rw [ite_eq_right h]; apply Finset.sum_eq_zero; intro a ha; rw [hterm]; exact ite_eq_right (fun hz => h ⟨a, (Finset.mem_filter.mp ha).2, hz⟩)

private theorem measurableSet_chronological {S : Type*} [MeasurableSpace S] (n : ℕ) : MeasurableSet {z : Fin n → ℝ × S | StrictMono (fun i => (z i).1)} := by
  have heq : {z : Fin n → ℝ × S | StrictMono (fun i => (z i).1)} = ⋂ i : Fin n, ⋂ j : Fin n, {z | i < j → (z i).1 < (z j).1} := by
    ext z; simp only [Set.mem_ofPred_eq, Set.mem_iInter]; rfl
  rw [heq]; apply MeasurableSet.iInter; intro i; apply MeasurableSet.iInter; intro j; by_cases hij : i < j
  · simpa only [hij, true_implies, Function.comp_def] using measurableSet_lt (measurable_fst.comp (measurable_pi_apply i)) (measurable_fst.comp (measurable_pi_apply j))
  · simp only [hij, false_implies, Set.ofPred_true, MeasurableSet.univ]

/-- The distinct-cell tensor kernels converge in `L²` to the full
chronological tensor power when the ordered partition mesh tends to zero.
Coverage is required only on the support of the test; cell boundaries
and order zero require no exceptional convention ([BI-6.1]). -/
theorem distinctCellKernel_tendsto_chronological_provider
    {S : Type*} [MeasurableSpace S] (ν : Measure S) [SigmaFinite ν]
    (k : Lp ℝ 2 ((volume : Measure ℝ).prod ν))
    (m : ℕ → ℕ) (C : (r : ℕ) → Fin (m r) → Set ℝ)
    (hC : ∀ r, IsOrderedTimeCells (C r))
    (hcover : ∀ r, TimeCellsCoverSupport ν (C r) k)
    (δ : ℕ → ℝ) (hδ : Tendsto δ atTop (𝓝 0))
    (hmesh : ∀ r, TimeCellMeshLE (C r) (δ r))
    (n : ℕ) :
    Tendsto (fun r => eLpNorm (fun z =>
      distinctCellKernel (fun i => (timeCellPart ν (C r i) ((hC r).1 i) k : (ℝ × S) → ℝ)) n z -
      chronologicalTensorKernel (k : (ℝ × S) → ℝ) n z)
      2 (Measure.pi (fun _ : Fin n => (volume : Measure ℝ).prod ν))) atTop (𝓝 0) := by
  classical
  let μ := (volume : Measure ℝ).prod ν; let Q := Measure.pi (fun _ : Fin n => μ); let B (r : ℕ) := distinctCellKernel (fun i => (C r i ×ˢ Set.univ).indicator (fun z => k z)) n
  let G (z : Fin n → ℝ × S) := ∏ i, k (z i); let H := chronologicalTensorKernel (k : (ℝ × S) → ℝ) n
  have hform (r : ℕ) (z : Fin n → ℝ × S) := distinctCellKernel_indicator_formula (m r) n (C r) (hC r) (k : (ℝ × S) → ℝ) z
  -- Pull the support coverage and the actual L² restrictions to the product space.
  have hcov : ∀ᵐ z ∂Q, ∀ r : ℕ, ∀ i : Fin n, k (z i) ≠ 0 → ∃ a, (z i).1 ∈ C r a := by
    apply ae_all_iff.mpr; intro r; apply ae_all_iff.mpr; intro i; exact (Measure.quasiMeasurePreserving_eval (fun _ : Fin n => μ) i).ae (hcover r)
  have hversion (r : ℕ) : distinctCellKernel (fun i => (timeCellPart ν (C r i) ((hC r).1 i) k : (ℝ × S) → ℝ)) n =ᵐ[Q] B r := by
    have hall : ∀ᵐ z ∂Q, ∀ i : Fin (m r), ∀ j : Fin n, timeCellPart ν (C r i) ((hC r).1 i) k (z j) = (C r i ×ˢ Set.univ).indicator (fun z => k z) (z j) := by
      apply ae_all_iff.mpr; intro i; apply ae_all_iff.mpr; intro j
      exact (Measure.quasiMeasurePreserving_eval (fun _ : Fin n => μ) j).ae (((Lp.memLp k).indicator (((hC r).1 i).prod MeasurableSet.univ)).coeFn_toLp)
    filter_upwards [hall] with z hz; unfold distinctCellKernel tensorKernel B; exact Finset.sum_congr rfl fun a _ => Finset.prod_congr rfl fun i _ => hz (a i) i
  -- At a tuple with increasing distinct times, sufficiently fine cells cannot repeat.
  have hpoint : ∀ᵐ z ∂Q, Tendsto (fun r => B r z) atTop (𝓝 (H z)) := by
    filter_upwards [hcov] with z hz; by_cases hzero : ∃ i, k (z i) = 0
    · obtain ⟨i, hi⟩ := hzero; have hG : G z = 0 := Finset.prod_eq_zero (Finset.mem_univ i) hi; have hH : H z = 0 := by simp only [H, chronologicalTensorKernel, hG, G, ite_self]
      apply tendsto_const_nhds.congr'; exact Eventually.of_forall fun r => by simp only [B, hform, show (∏ i, k (z i)) = 0 from hG, ite_self, hH]
    · have hk : ∀ i, k (z i) ≠ 0 := fun i hi => hzero ⟨i, hi⟩; by_cases hmono : StrictMono (fun i => (z i).1)
      · have hgaps : ∀ᶠ r in atTop, ∀ i j : Fin n, i < j → δ r < (z j).1 - (z i).1 := by
          apply eventually_all.mpr; intro i; apply eventually_all.mpr; intro j; by_cases hij : i < j
          · exact (hδ.eventually (gt_mem_nhds (sub_pos.mpr (hmono hij)))).mono fun r hr _ => hr
          · exact Eventually.of_forall fun _ h => (hij h).elim
        apply tendsto_const_nhds.congr'; filter_upwards [hgaps] with r hr; choose a ha using fun i => hz r i (hk i); have hma : StrictMono a := by
          intro i j hij; rcases lt_trichotomy (a i) (a j) with hlt | heq | hgt
          · exact hlt
          · have hmesh' := hmesh r (a i) (z i).1 (ha i) (z j).1 (heq ▸ ha j)
            have hle : (z j).1 - (z i).1 ≤ δ r := (le_abs_self _).trans (by simpa only [abs_sub_comm] using hmesh'); exact ((hr i j hij).not_ge hle).elim
          · exact ((hmono hij).not_gt ((hC r).2 _ _ hgt _ (ha j) _ (ha i))).elim
        simp only [B, hform, H, chronologicalTensorKernel, hmono, ↓reduceIte]; exact (ite_eq_left ⟨a, hma, ha⟩).symm
      · have hn (r : ℕ) : ¬ ∃ a : Fin n → Fin (m r), StrictMono a ∧ ∀ i, (z i).1 ∈ C r (a i) := by
          rintro ⟨a, ha, hc⟩; exact hmono (fun i j hij => (hC r).2 _ _ (ha hij) _ (hc i) _ (hc j))
        apply tendsto_const_nhds.congr'; exact Eventually.of_forall fun r => by simp only [B, hform, hn r, H, chronologicalTensorKernel, hmono, ↓reduceIte]
  -- Every error is either zero or the tensor product, which gives one L² majorant.
  have hbound (r : ℕ) (z : Fin n → ℝ × S) : |B r z - H z| ≤ |G z| := by
    rw [show B r z = _ from hform r z]; unfold H chronologicalTensorKernel; change |(if _ then G z else 0) - (if _ then G z else 0)| ≤ |G z|
    split_ifs <;> simp only [sub_self, sub_zero, zero_sub, abs_neg, abs_zero, abs_nonneg, le_refl]
  have hBmeas (r : ℕ) : StronglyMeasurable (B r) := by
    unfold B distinctCellKernel tensorKernel; apply Finset.stronglyMeasurable_fun_sum; intro a _; exact Finset.stronglyMeasurable_fun_prod _ fun i _ =>
      ((Lp.stronglyMeasurable k).indicator (((hC r).1 (a i)).prod MeasurableSet.univ)).comp_measurable (measurable_pi_apply i)
  have hmset : MeasurableSet {z : Fin n → ℝ × S | StrictMono (fun i => (z i).1)} := measurableSet_chronological n
  have hGmeas : StronglyMeasurable G := Finset.stronglyMeasurable_fun_prod _ fun i _ =>
    (Lp.stronglyMeasurable k).comp_measurable (measurable_pi_apply i)
  have hHeq : H = {z : Fin n → ℝ × S | StrictMono (fun i => (z i).1)}.indicator G := by
    funext z; by_cases hz : StrictMono (fun i => (z i).1) <;>
      simp only [H, chronologicalTensorKernel, Set.indicator_apply, Set.mem_ofPred_eq, hz, ↓reduceIte, G]
  have hHmeas : StronglyMeasurable H := by rw [hHeq]; exact hGmeas.indicator hmset
  have hGmem : MemLp G 2 Q := (memLp_congr_ae (tensorLp_spec μ n (fun _ => k)).1).mp (Lp.memLp _); have hsq : Integrable (fun z => G z ^ 2) Q := hGmem.integrable_sq
  have herrmeas (r : ℕ) : StronglyMeasurable (fun z => B r z - H z) := (hBmeas r).sub hHmeas
  have hsqd (r : ℕ) : Integrable (fun z => (B r z - H z) ^ 2) Q := hsq.mono' ((herrmeas r).measurable.pow_const 2).aestronglyMeasurable (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).mpr (hbound r z))
  have hlimsq : Tendsto (fun r => ∫ z, (B r z - H z) ^ 2 ∂Q) atTop (𝓝 0) := by
    have hlim := tendsto_integral_of_dominated_convergence (fun z => G z ^ 2) (fun r => ((herrmeas r).measurable.pow_const 2).aestronglyMeasurable) hsq
      (fun r => ae_of_all _ fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).mpr (hbound r z))
      (hpoint.mono fun z hz => by simpa only [sub_self, zero_pow (by norm_num : (2 : ℕ) ≠ 0)] using ((hz.sub_const (H z)).pow 2))
    simpa only [integral_zero] using hlim
  have hnorm (r : ℕ) : eLpNorm (fun z => B r z - H z) 2 Q = ENNReal.ofReal ((∫ z, (B r z - H z) ^ 2 ∂Q) ^ (2 : ℝ)⁻¹) := by
    have hmem := (memLp_two_iff_integrable_sq (herrmeas r).aestronglyMeasurable).mpr (hsqd r)
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] using hmem.eLpNorm_eq_integral_rpow_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) ENNReal.ofNat_ne_top
  have ht : Tendsto (fun r => eLpNorm (fun z => B r z - H z) 2 Q) atTop (𝓝 0) := by
    simp_rw [hnorm]; have hp := (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹)).tendsto 0
    simpa only [Real.zero_rpow (by norm_num : (2 : ℝ)⁻¹ ≠ 0), ENNReal.ofReal_zero, Function.comp_apply] using ENNReal.tendsto_ofReal (hp.comp hlimsq)
  apply ht.congr'; exact Eventually.of_forall fun r => (eLpNorm_congr_ae ((hversion r).sub (EventuallyEq.rfl))).symm

private theorem splits_of_diffuse_time {T : Type*} [MeasurableSpace T] (μ : Measure T) [SigmaFinite μ] (τ : T → ℝ) (hτ : Measurable τ) (hnull : ∀ t, μ {x | τ x = t} = 0)
    (s : Set T) (hs : MeasurableSet s) (hpos : 0 < μ s) :
    ∃ t ⊆ s, MeasurableSet t ∧ 0 < μ t ∧ μ t < μ s := by
  obtain ⟨u, hu, hus, hup, huf⟩ := Measure.exists_subset_measure_lt_top hs hpos; let ν := μ.restrict u; have : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr huf.ne
  have : NeZero ν := ⟨fun hz => hup.ne' (Measure.restrict_eq_zero.mp hz)⟩; have hne : ∀ b : ℝ, ∃ᵐ x ∂ν, τ x ≠ b := by
    intro b; have hz : ν {x | τ x = b} = 0 := by
      apply le_antisymm _ bot_le; exact (Measure.restrict_apply_le _ _).trans_eq (hnull b)
    have hae : ∀ᵐ x ∂ν, τ x ≠ b := by rw [ae_iff]; simpa only [not_not] using hz
    exact hae.frequently
  obtain ⟨a, b, hab, ha, hb⟩ := exists_ne_forall_mem_nhds_pos_measure_preimage hne; let r := dist a b / 3; have hr : 0 < r := div_pos (dist_pos.mpr hab) (by norm_num)
  have hapos := ha _ (Metric.ball_mem_nhds a hr); have hbpos := hb _ (Metric.ball_mem_nhds b hr)
  have hdisj : Disjoint (τ ⁻¹' Metric.ball a r) (τ ⁻¹' Metric.ball b r) := (Metric.ball_disjoint_ball (by dsimp [r]; linarith [dist_nonneg (x := a) (y := b)])).preimage τ
  have hm : MeasurableSet (τ ⁻¹' Metric.ball a r) := hτ Metric.isOpen_ball.measurableSet; have hlt : ν (τ ⁻¹' Metric.ball a r) < ν Set.univ := by
    apply lt_of_lt_of_le (ENNReal.lt_add_right (measure_ne_top _ _) hbpos.ne'); rw [← measure_union hdisj (hτ Metric.isOpen_ball.measurableSet)]
    exact measure_mono (Set.subset_univ _)
  refine ⟨u ∩ τ ⁻¹' Metric.ball a r, Set.inter_subset_left.trans hus, hu.inter hm, ?_, ?_⟩
  · simpa only [ν, Measure.restrict_apply hm, Set.inter_comm] using hapos
  · have ht : μ (u ∩ τ ⁻¹' Metric.ball a r) < μ u := by
      simpa only [ν, Measure.restrict_apply hm, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Set.inter_univ, Set.inter_comm] using hlt
    exact ht.trans_le (measure_mono hus)

private theorem measurableSet_injective_fin {T : Type*} [MeasurableSpace T] (n : ℕ) (f : Fin n → T → ℝ) (hf : ∀ i, Measurable (f i)) :
    MeasurableSet {z | Function.Injective (fun i => f i z)} := by
  have he : {z | Function.Injective (fun i => f i z)} = ⋂ i : Fin n, ⋂ j : Fin n, {z | i ≠ j → f i z ≠ f j z} := by
    ext z; simp only [Set.mem_ofPred_eq, Set.mem_iInter]; exact ⟨fun h _ _ hij => fun he => hij (h he), fun h i j he => by_contra fun hij => h i j hij he⟩
  rw [he]; apply MeasurableSet.iInter; intro i; apply MeasurableSet.iInter; intro j; by_cases hij : i = j
  · simp only [hij, ne_eq, not_true_eq_false, false_implies, Set.ofPred_true, MeasurableSet.univ]
  · simpa only [hij, ne_eq, not_false_eq_true, true_implies, Set.compl_ofPred] using (measurableSet_eq_fun (hf i) (hf j)).compl
private theorem ae_injective_time {T : Type*} [MeasurableSpace T] (μ : Measure T) [SigmaFinite μ] (τ : T → ℝ) (hτ : Measurable τ) (hnull : ∀ t, μ {x | τ x = t} = 0) (n : ℕ) :
    ∀ᵐ z ∂Measure.pi (fun _ : Fin n => μ), Function.Injective (fun i => τ (z i)) := by
  induction n with
  | zero => exact ae_of_all _ fun z i => i.elim0
  | succ n ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => T) 0; have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) 0
    have hp : ∀ᵐ p : T × (Fin n → T) ∂μ.prod (Measure.pi (fun _ : Fin n => μ)), Function.Injective (fun i => τ (e.symm p i)) := by
      apply (Measure.ae_prod_iff_ae_ae (measurableSet_injective_fin (n + 1) (fun i p => τ (e.symm p i)) (fun i => hτ.comp ((measurable_pi_apply i).comp e.symm.measurable)))).mpr
      apply ae_of_all; intro x; have hne : ∀ᵐ z ∂Measure.pi (fun _ : Fin n => μ), ∀ j, τ (z j) ≠ τ x := by
        apply ae_all_iff.mpr; intro j; have hbase : ∀ᵐ t ∂μ, τ t ≠ τ x := by
          rw [ae_iff]; simpa only [not_not] using hnull (τ x)
        exact (Measure.quasiMeasurePreserving_eval (fun _ : Fin n => μ) j).ae hbase
      filter_upwards [ih, hne] with z hz hzx; have heq : e.symm (x, z) = Fin.cons x z := by
        simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Fin.zero_succAbove]
        change Fin.insertNth (α := fun _ => T) 0 x z = Fin.cons (α := fun _ => T) x z; exact Fin.insertNth_zero' _ _
      rw [heq]; intro i j; refine Fin.cases ?_ (fun i' => ?_) i
      · refine Fin.cases ?_ (fun j' => ?_) j
        · intro _; rfl
        · intro hij; exact (hzx j' (by simpa only [Fin.cons_zero, Fin.cons_succ] using hij.symm)).elim
      · refine Fin.cases ?_ (fun j' => ?_) j
        · intro hij; exact (hzx i' (by simpa only [Fin.cons_zero, Fin.cons_succ] using hij)).elim
        · intro hij; exact congrArg Fin.succ (hz (by simpa only [Fin.cons_succ] using hij))
    have hlift := hmp.quasiMeasurePreserving.ae hp; filter_upwards [hlift] with z hz; simpa only [e, MeasurableEquiv.symm_apply_apply] using hz

private theorem perm_eq_sort_of_strictMono {n : ℕ} (t : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) (h : StrictMono (fun i => t (σ i))) : σ = Tuple.sort t :=
  Tuple.eq_sort_iff.mpr ⟨h.monotone, fun _ _ hij he => ((h hij).ne he).elim⟩

/-- Symmetric tensor powers and their chronological restrictions have
the explicit factorial relation for the accepted off-diagonal operator.
Lebesgue time has null diagonals; the spatial measure may have atoms.
Both norm formulas and the integral relation retain order zero ([BI-6.1]). -/
theorem tensorKernel_chronological_normalization_provider
    {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω]
    (ν : Measure S) [SigmaFinite ν] (P : Measure Ω)
    (W : Lp ℝ 2 ((volume : Measure ℝ).prod ν) → Ω → ℝ) (hW : IsIsonormalProcess P W)
    (n : ℕ)
    (I : Lp ℝ 2 (Measure.pi (fun _ : Fin n => (volume : Measure ℝ).prod ν)) →L[ℝ] Lp ℝ 2 P)
    (hI : IsOffDiagonalMultipleWienerIntegral ((volume : Measure ℝ).prod ν) P W n I)
    (k : Lp ℝ 2 ((volume : Measure ℝ).prod ν)) :
    ∃ F G : Lp ℝ 2 (Measure.pi (fun _ : Fin n => (volume : Measure ℝ).prod ν)), (F : (Fin n → ℝ × S) → ℝ) =ᵐ[Measure.pi (fun _ : Fin n => (volume : Measure ℝ).prod ν)]
        tensorKernel (fun _ => (k : (ℝ × S) → ℝ)) ∧
      (G : (Fin n → ℝ × S) → ℝ) =ᵐ[Measure.pi (fun _ : Fin n => (volume : Measure ℝ).prod ν)] chronologicalTensorKernel (k : (ℝ × S) → ℝ) n ∧
      I F = (Nat.factorial n : ℝ) • I G ∧
      ‖F‖ ^ 2 = ‖k‖ ^ (2 * n) ∧
      ‖G‖ ^ 2 = ‖k‖ ^ (2 * n) / (Nat.factorial n : ℝ) ∧
      ‖I F‖ ^ 2 = (Nat.factorial n : ℝ) * ‖k‖ ^ (2 * n) ∧
      ‖I G‖ ^ 2 = ‖k‖ ^ (2 * n) / (Nat.factorial n : ℝ) := by
  classical
  let μ := (volume : Measure ℝ).prod ν; let Q := Measure.pi (fun _ : Fin n => μ); let A := {z : Fin n → ℝ × S | StrictMono (fun i => (z i).1)}
  have hmA : MeasurableSet A := measurableSet_chronological n; obtain ⟨F, hF, hFnorm⟩ := exists_tensorKernel_lp_provider μ n (fun _ => k)
  let G : Lp ℝ 2 Q := ((Lp.memLp F).indicator hmA).toLp (A.indicator (fun z => F z)); have hG : (G : (Fin n → ℝ × S) → ℝ) =ᵐ[Q] chronologicalTensorKernel (k : (ℝ × S) → ℝ) n := by
    filter_upwards [((Lp.memLp F).indicator hmA).coeFn_toLp, hF] with z hz hFz; rw [hz]; by_cases h : StrictMono (fun i => (z i).1)
    · rw [Set.indicator_of_mem h, chronologicalTensorKernel, ite_eq_left h]; exact hFz
    · rw [Set.indicator_of_notMem h, chronologicalTensorKernel, ite_eq_right h]
  have hnull (t : ℝ) : μ {x | x.1 = t} = 0 := by
    have he : {x : ℝ × S | x.1 = t} = {t} ×ˢ Set.univ := by ext x; simp
    rw [he, Measure.prod_prod, measure_singleton, zero_mul]
  have hsplit := splits_of_diffuse_time μ Prod.fst measurable_fst hnull; let e (σ : Equiv.Perm (Fin n)) := MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ × S) σ
  let U (σ : Equiv.Perm (Fin n)) : Lp ℝ 2 Q →ₗᵢ[ℝ] Lp ℝ 2 Q := Lp.compMeasurePreservingₗᵢ ℝ _ (measurePreserving_piCongrLeft (fun _ : Fin n => μ) σ)
  have heval (σ : Equiv.Perm (Fin n)) (z : Fin n → ℝ × S) (i : Fin n) : e σ z i = z (σ.symm i) := by
    have he := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => ℝ × S) σ z (σ.symm i); simpa only [Equiv.apply_symm_apply] using he
  have hU (σ : Equiv.Perm (Fin n)) (X : Lp ℝ 2 Q) : (U σ X : (Fin n → ℝ × S) → ℝ) =ᵐ[Q] fun z => X (e σ z) := by
    change (Lp.compMeasurePreserving (e σ) (measurePreserving_piCongrLeft (fun _ : Fin n => μ) σ) X : (Fin n → ℝ × S) → ℝ) =ᵐ[Q] _
    exact Lp.coeFn_compMeasurePreserving X (measurePreserving_piCongrLeft (fun _ : Fin n => μ) σ)
  have hUG (σ : Equiv.Perm (Fin n)) : (U σ G : (Fin n → ℝ × S) → ℝ) =ᵐ[Q] fun z => chronologicalTensorKernel (k : (ℝ × S) → ℝ) n (e σ z) := by
    filter_upwards [hU σ G, (measurePreserving_piCongrLeft (fun _ : Fin n => μ) σ).quasiMeasurePreserving.ae hG] with z hz hGz; exact hz.trans hGz
  -- Distinct chronological permutations have disjoint supports.
  have hperm (z : Fin n → ℝ × S) (σ ρ : Equiv.Perm (Fin n)) (hσ : StrictMono (fun i => (e σ z i).1)) (hρ : StrictMono (fun i => (e ρ z i).1)) : σ = ρ := by
    have hs := perm_eq_sort_of_strictMono (fun i => (z i).1) σ.symm (by simpa only [heval] using hσ)
    have hr := perm_eq_sort_of_strictMono (fun i => (z i).1) ρ.symm (by simpa only [heval] using hρ); have he := congrArg Equiv.symm (hs.trans hr.symm)
    simpa only [Equiv.symm_symm] using he
  have horth : Pairwise (fun σ ρ : Equiv.Perm (Fin n) => inner ℝ (U σ G) (U ρ G) = 0) := by
    intro σ ρ hne; rw [L2.inner_def]; apply integral_eq_zero_of_ae; filter_upwards [hUG σ, hUG ρ] with z hz hz'; rw [hz, hz']; by_cases hs : StrictMono (fun i => (e σ z i).1)
    · have hr : ¬ StrictMono (fun i => (e ρ z i).1) := fun hr => hne (hperm z σ ρ hs hr); simp only [chronologicalTensorKernel, hr, ↓reduceIte, inner_zero_right, Pi.zero_apply]
    · simp only [chronologicalTensorKernel, hs, ↓reduceIte, inner_zero_left, Pi.zero_apply]
  -- Null time diagonals leave exactly one increasing ordering of almost every tuple.
  have hdecomp : F = ∑ σ : Equiv.Perm (Fin n), U σ G := by
    apply Lp.ext; filter_upwards [hF, Lp.coeFn_finsetSum Finset.univ (fun σ : Equiv.Perm (Fin n) => U σ G), ae_all_iff.mpr hUG, ae_injective_time μ Prod.fst measurable_fst hnull n]
      with z hz hsum hGz hinj
    rw [hz, hsum, Finset.sum_apply]; simp_rw [hGz]; let σ : Equiv.Perm (Fin n) := (Tuple.sort (fun i => (z i).1)).symm; have hσ : StrictMono (fun i => (e σ z i).1) := by
      have hm := (Tuple.monotone_sort (fun i => (z i).1)).strictMono_of_injective (hinj.comp (Tuple.sort (fun i => (z i).1)).injective)
      simpa only [σ, Equiv.symm_symm, heval, Function.comp_def] using hm
    rw [Finset.sum_eq_single σ]
    · rw [chronologicalTensorKernel, ite_eq_left hσ]; simp only [tensorKernel, heval]; exact (Equiv.prod_comp σ.symm (fun i => k (z i))).symm
    · intro ρ _ hρσ; have hr : ¬ StrictMono (fun i => (e ρ z i).1) := fun hr => hρσ (hperm z ρ σ hr hσ); rw [chronologicalTensorKernel, ite_eq_right hr]
    · simp only [Finset.mem_univ, not_true_eq_false, false_implies]
  have hFmass : ‖F‖ ^ 2 = (Nat.factorial n : ℝ) * ‖G‖ ^ 2 := by
    rw [hdecomp, norm_sum_sq_of_pairwise_inner_eq_zero _ horth]
    simp only [LinearIsometry.norm_map, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  have hFpower : ‖F‖ ^ 2 = ‖k‖ ^ (2 * n) := by simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul] using hFnorm
  -- The full tensor is permutation invariant, while restriction is multiplication by an indicator.
  have hUF (σ : Equiv.Perm (Fin n)) : U σ F = F := by
    apply Lp.ext; filter_upwards [hU σ F, hF, (measurePreserving_piCongrLeft (fun _ : Fin n => μ) σ).quasiMeasurePreserving.ae hF] with z hz hFz hFz'; rw [hz, hFz, hFz']
    change (∏ i, k (e σ z i)) = ∏ i, k (z i); simp_rw [heval]; exact Equiv.prod_comp σ.symm (fun i => k (z i))
  have hFG : inner ℝ F G = ‖G‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def]; apply integral_congr_ae; filter_upwards [hF, hG] with z hFz hGz; rw [hFz, hGz]
    by_cases hz : StrictMono (fun i => (z i).1)
    · rw [chronologicalTensorKernel, ite_eq_left hz]; rfl
    · rw [chronologicalTensorKernel, ite_eq_right hz, inner_zero_right, inner_zero_left]
  have hIFnorm : ‖I F‖ ^ 2 = (Nat.factorial n : ℝ) * ‖F‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_offDiagonal_eq_sum_permutations μ hsplit P W hW n I hI]; change (∑ σ : Equiv.Perm (Fin n), inner ℝ F (U σ F)) = _
    simp only [hUF, real_inner_self_eq_norm_sq, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  have hIGnorm : ‖I G‖ ^ 2 = ‖G‖ ^ 2 := by
    have hsupport : ∀ᵐ z ∂Q, ¬ StrictMono (fun i => (z i).1) → G z = 0 := by filter_upwards [hG] with z hz hn; rw [hz, chronologicalTensorKernel, ite_eq_right hn]
    simpa only [real_inner_self_eq_norm_sq] using inner_offDiagonal_of_strictMono μ hsplit P W hW n I hI Prod.fst G G hsupport hsupport
  have hcross : inner ℝ (I F) (I G) = (Nat.factorial n : ℝ) * ‖G‖ ^ 2 := by
    rw [inner_offDiagonal_eq_sum_permutations μ hsplit P W hW n I hI]; change (∑ σ : Equiv.Perm (Fin n), inner ℝ F (U σ G)) = _
    have hterm (σ : Equiv.Perm (Fin n)) : inner ℝ F (U σ G) = ‖G‖ ^ 2 := by
      calc
        _ = inner ℝ (U σ F) (U σ G) := by rw [hUF]
        _ = inner ℝ F G := LinearIsometry.inner_map_map _ _ _
        _ = _ := hFG
    simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  have hIeq : I F = (Nat.factorial n : ℝ) • I G := by
    apply sub_eq_zero.mp; apply norm_eq_zero.mp; apply (sq_eq_zero_iff).mp
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hIFnorm, hIGnorm, hcross, hFmass]; ring
  have ha : (Nat.factorial n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n); have hGpower : ‖G‖ ^ 2 = ‖k‖ ^ (2 * n) / (Nat.factorial n : ℝ) := by
    apply (eq_div_iff ha).mpr; rw [mul_comm, ← hFmass, hFpower]
  exact ⟨F, G, hF, hG, hIeq, hFpower, hGpower, hIFnorm.trans (by rw [hFpower]), hIGnorm.trans hGpower⟩

end GaussianAnalysis

end
