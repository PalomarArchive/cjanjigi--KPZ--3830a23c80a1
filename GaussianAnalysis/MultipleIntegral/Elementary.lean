module
public import GaussianAnalysis.WhiteNoise.Defs
public import GaussianAnalysis.MultipleIntegral.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Covariance
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Products over disjoint white-noise cells

Products of white-noise evaluations on disjoint cells have a permutation-sum
cross inner product. A common cell refinement reduces the calculation to
independent centered Gaussian moments, as used in [BI-6.1].
-/

@[expose] public section
namespace GaussianAnalysis
open MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace
open scoped ENNReal NNReal InnerProductSpace

/-- A finite product of real functions with moments of all finite orders has moments of every
finite positive order. -/
private lemma memLp_fun_prod_of_forall {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] (s : Finset ι) (f : ι → Ω → ℝ)
    (hf : ∀ i ∈ s, ∀ p : ℝ≥0∞, p ≠ ∞ → MemLp (f i) p P) {q : ℝ≥0∞} (hq : q ≠ ∞) :
    MemLp (fun ω => ∏ i ∈ s, f i ω) q P := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simpa using memLp_const (1 : ℝ)
  have hc0 : (s.card : ℝ≥0∞) ≠ 0 := by simpa using hs.card_pos.ne'
  have hct : (s.card : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
  have h := MemLp.fun_prod (s := s) (p := fun _ => (s.card : ℝ≥0∞) * q)
    (fun i hi => hf i hi _ (ENNReal.mul_ne_top hct hq))
  have h1 : (s.card : ℝ≥0∞) * ((s.card : ℝ≥0∞) * q)⁻¹ = q⁻¹ := by
    rw [ENNReal.mul_inv (Or.inl hc0) (Or.inl hct), ← mul_assoc,
      ENNReal.mul_inv_cancel hc0 hct, one_mul]
  have hexp : (∑ _i ∈ s, ((s.card : ℝ≥0∞) * q)⁻¹)⁻¹ = q := by
    rw [Finset.sum_const, nsmul_eq_mul, h1, inv_inv]
  rwa [hexp] at h

/-- Almost-sure linearity for pairs gives almost-sure linearity for finite sums. -/
private lemma ae_eq_sum_of_linear {H Ω ι : Type*} [AddCommGroup H] [Module ℝ H]
    [MeasurableSpace Ω] {P : Measure Ω} (W : H → Ω → ℝ)
    (hlin : ∀ (a b : ℝ) (f g : H), ∀ᵐ ω ∂P, W (a • f + b • g) ω = a * W f ω + b * W g ω)
    (s : Finset ι) (f : ι → H) :
    W (∑ i ∈ s, f i) =ᵐ[P] fun ω => ∑ i ∈ s, W (f i) ω := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [hlin 0 0 0 0] with ω h
    simpa using h
  | insert a s ha ih =>
    filter_upwards [hlin 1 1 (f a) (∑ i ∈ s, f i), ih] with ω h1 h2
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← h2]
    simpa using h1

/-- Pointwise splitting of an indicator along a disjoint family. -/
private lemma indicator_one_eq_diff_add_sum {T : Type*} {k : ℕ} (S : Set T) (D : Fin k → Set T)
    (hD : Pairwise (Function.onFun Disjoint D)) (x : T) :
    S.indicator (fun _ => (1 : ℝ)) x = (S \ ⋃ j, D j).indicator (fun _ => (1 : ℝ)) x +
      ∑ j, (S ∩ D j).indicator (fun _ => (1 : ℝ)) x := by
  classical
  by_cases hx : x ∈ S
  · by_cases hU : x ∈ ⋃ j, D j
    · obtain ⟨j0, hj0⟩ := Set.mem_iUnion.mp hU
      rw [Set.indicator_of_mem hx, Set.indicator_of_notMem (fun h => h.2 hU), zero_add,
        Finset.sum_eq_single j0]
      · rw [Set.indicator_of_mem (show x ∈ S ∩ D j0 from ⟨hx, hj0⟩)]
      · intro j _ hj
        rw [Set.indicator_of_notMem]
        exact fun h => Set.disjoint_left.mp (show Disjoint (D j) (D j0) from hD hj) h.2 hj0
      · intro h
        exact absurd (Finset.mem_univ j0) h
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (show x ∈ S \ ⋃ j, D j from ⟨hx, hU⟩),
        Finset.sum_eq_zero, add_zero]
      intro j _
      rw [Set.indicator_of_notMem]
      exact fun h => hU (Set.mem_iUnion.mpr ⟨j, h.2⟩)
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (fun h => hx h.1),
      Finset.sum_eq_zero, add_zero]
    intro j _
    rw [Set.indicator_of_notMem]
    exact fun h => hx h.1

/-- Disjoint-cell white-noise products have the permutation-sum cross inner product
used in [BI-6.1]. -/
theorem exists_offDiagonal_product_cross_inner {T Ω : Type*}
    [MeasurableSpace T] [MeasurableSpace Ω] (μ : Measure T)
    (P : Measure Ω)
    (W : Lp ℝ 2 μ → Ω → ℝ) (hW : IsWhiteNoise μ P W)
    (k : ℕ) (A B : Fin k → Set T)
    (hA : ∀ i, MeasurableSet (A i)) (hB : ∀ i, MeasurableSet (B i))
    (hAf : ∀ i, μ (A i) ≠ ∞) (hBf : ∀ i, μ (B i) ≠ ∞)
    (hdA : Pairwise (Function.onFun Disjoint A))
    (hdB : Pairwise (Function.onFun Disjoint B)) :
    ∃ X Y : Lp ℝ 2 P,
      (X : Ω → ℝ) =ᵐ[P] (fun ω =>
        ∏ i, W (indicatorConstLp 2 (hA i) (hAf i) (1 : ℝ)) ω) ∧
      (Y : Ω → ℝ) =ᵐ[P] (fun ω =>
        ∏ i, W (indicatorConstLp 2 (hB i) (hBf i) (1 : ℝ)) ω) ∧
      inner ℝ X Y = ∑ σ : Equiv.Perm (Fin k),
        ∏ i, μ.real (A i ∩ B (σ i)) := by
  classical
  obtain ⟨hmeasW, hGP, hcent, hlin, hcov⟩ := hW
  have hP : IsProbabilityMeasure P := hGP.isProbabilityMeasure
  have hmom : ∀ (f : Lp ℝ 2 μ) (p : ℝ≥0∞), p ≠ ∞ → MemLp (W f) p P :=
    fun f p hp => (hGP.hasGaussianLaw_eval f).memLp hp
  -- the two products and their L² classes
  have hXmem : MemLp (fun ω => ∏ i, W (indicatorConstLp 2 (hA i) (hAf i) (1 : ℝ)) ω) 2 P :=
    memLp_fun_prod_of_forall _ _ (fun i _ p hp => hmom _ p hp) ENNReal.ofNat_ne_top
  have hYmem : MemLp (fun ω => ∏ i, W (indicatorConstLp 2 (hB i) (hBf i) (1 : ℝ)) ω) 2 P :=
    memLp_fun_prod_of_forall _ _ (fun i _ p hp => hmom _ p hp) ENNReal.ofNat_ne_top
  refine ⟨hXmem.toLp _, hYmem.toLp _, hXmem.coeFn_toLp, hYmem.coeFn_toLp, ?_⟩
  -- the common refinement into cells
  obtain ⟨cell, hc1, hc2, hc3⟩ : ∃ cell : (Fin k × Fin k) ⊕ (Fin k ⊕ Fin k) → Set T,
      (∀ i j, cell (Sum.inl (i, j)) = A i ∩ B j) ∧
      (∀ i, cell (Sum.inr (Sum.inl i)) = A i \ ⋃ j, B j) ∧
      (∀ j, cell (Sum.inr (Sum.inr j)) = B j \ ⋃ i, A i) :=
    ⟨Sum.elim (fun ij => A ij.1 ∩ B ij.2) (Sum.elim (fun i => A i \ ⋃ j, B j)
      (fun j => B j \ ⋃ i, A i)), fun _ _ => rfl, fun _ => rfl, fun _ => rfl⟩
  have hcm : ∀ c, MeasurableSet (cell c) := by
    rintro (⟨i, j⟩ | i | j)
    · rw [hc1]; exact (hA i).inter (hB j)
    · rw [hc2]; exact (hA i).diff (MeasurableSet.iUnion hB)
    · rw [hc3]; exact (hB j).diff (MeasurableSet.iUnion hA)
  have hcf : ∀ c, μ (cell c) ≠ ∞ := by
    rintro (⟨i, j⟩ | i | j)
    · rw [hc1]; exact ((measure_mono Set.inter_subset_left).trans_lt (hAf i).lt_top).ne
    · rw [hc2]; exact ((measure_mono Set.sdiff_subset).trans_lt (hAf i).lt_top).ne
    · rw [hc3]; exact ((measure_mono Set.sdiff_subset).trans_lt (hBf j).lt_top).ne
  have hcd : ∀ c c', c ≠ c' → Disjoint (cell c) (cell c') := by
    rintro (⟨i, j⟩ | i | j) (⟨i', j'⟩ | i' | j') hne
    · rw [hc1, hc1]
      by_cases hi : i = i'
      · subst hi
        have hj : j ≠ j' := by rintro rfl; exact hne rfl
        exact Disjoint.mono Set.inter_subset_right Set.inter_subset_right (hdB hj)
      · exact Disjoint.mono Set.inter_subset_left Set.inter_subset_left (hdA hi)
    · rw [hc1, hc2]
      exact Set.disjoint_left.mpr fun x hx hx' => hx'.2 (Set.mem_iUnion.mpr ⟨j, hx.2⟩)
    · rw [hc1, hc3]
      exact Set.disjoint_left.mpr fun x hx hx' => hx'.2 (Set.mem_iUnion.mpr ⟨i, hx.1⟩)
    · rw [hc2, hc1]
      exact Set.disjoint_left.mpr fun x hx hx' => hx.2 (Set.mem_iUnion.mpr ⟨j', hx'.2⟩)
    · rw [hc2, hc2]
      have hi : i ≠ i' := by rintro rfl; exact hne rfl
      exact Disjoint.mono Set.sdiff_subset Set.sdiff_subset (hdA hi)
    · rw [hc2, hc3]
      exact Set.disjoint_left.mpr fun x hx hx' => hx'.2 (Set.mem_iUnion.mpr ⟨i, hx.1⟩)
    · rw [hc3, hc1]
      exact Set.disjoint_left.mpr fun x hx hx' => hx.2 (Set.mem_iUnion.mpr ⟨i', hx'.1⟩)
    · rw [hc3, hc2]
      exact Set.disjoint_left.mpr fun x hx hx' => hx.2 (Set.mem_iUnion.mpr ⟨i', hx'.1⟩)
    · rw [hc3, hc3]
      have hj : j ≠ j' := by rintro rfl; exact hne rfl
      exact Disjoint.mono Set.sdiff_subset Set.sdiff_subset (hdB hj)
  -- the cell variables
  let ind : (Fin k × Fin k) ⊕ (Fin k ⊕ Fin k) → Lp ℝ 2 μ :=
    fun c => indicatorConstLp 2 (hcm c) (hcf c) (1 : ℝ)
  let G : (Fin k × Fin k) ⊕ (Fin k ⊕ Fin k) → Ω → ℝ := fun c => W (ind c)
  have hipc : ∀ c c', inner ℝ (ind c) (ind c') = μ.real (cell c ∩ cell c') := by
    intro c c'
    simp only [ind]
    rw [L2.inner_indicatorConstLp_indicatorConstLp (𝕜 := ℝ) (hcm c) (hcm c') (hcf c) (hcf c')]
    simp
  have hm0 : ∀ c, ∫ ω, G c ω ^ 0 ∂P = 1 := by
    intro c
    simp
  have hm1 : ∀ c, ∫ ω, G c ω ^ 1 ∂P = 0 := by
    intro c
    simpa using (hcent (ind c)).2
  have hm2 : ∀ c, ∫ ω, G c ω ^ 2 ∂P = μ.real (cell c) := by
    intro c
    simp only [sq, G]
    rw [(hcov (ind c) (ind c)).2, hipc, Set.inter_self]
  have hGlaw : HasGaussianLaw (fun ω => (G · ω)) P := by
    have h1 := (hGP.comp_right ind).hasGaussianLaw
      (Finset.univ : Finset ((Fin k × Fin k) ⊕ (Fin k ⊕ Fin k)))
    let L : (↥(Finset.univ : Finset ((Fin k × Fin k) ⊕ (Fin k ⊕ Fin k))) → ℝ) →L[ℝ]
        ((Fin k × Fin k) ⊕ (Fin k ⊕ Fin k) → ℝ) :=
      { toFun x c := x ⟨c, Finset.mem_univ c⟩
        map_add' := by intros; rfl
        map_smul' := by intros; rfl }
    have h2 := h1.map L
    convert h2 using 1
    funext ω c
    rfl
  have hind : iIndepFun G P := by
    refine hGlaw.iIndepFun_of_covariance_eq_zero fun c c' hne => ?_
    simp only [covariance, G, (hcent _).2, sub_zero]
    rw [(hcov (ind c) (ind c')).2, hipc, (hcd c c' hne).inter_eq, measureReal_empty]
  -- the moment of a product of distinct cell variables against another
  have hcore : ∀ Sa Sb : Finset ((Fin k × Fin k) ⊕ (Fin k ⊕ Fin k)),
      ∫ ω, (∏ c ∈ Sa, G c ω) * (∏ c ∈ Sb, G c ω) ∂P =
        if Sa = Sb then ∏ c ∈ Sa, μ.real (cell c) else 0 := by
    intro Sa Sb
    let n : (Fin k × Fin k) ⊕ (Fin k ⊕ Fin k) → ℕ :=
      fun c => (if c ∈ Sa then 1 else 0) + (if c ∈ Sb then 1 else 0)
    have hpow : ∀ (S : Finset ((Fin k × Fin k) ⊕ (Fin k ⊕ Fin k))) ω,
        ∏ c, G c ω ^ (if c ∈ S then 1 else 0) = ∏ c ∈ S, G c ω := by
      intro S ω
      rw [← Fintype.prod_ite_mem S]
      refine Finset.prod_congr rfl fun c _ => ?_
      split_ifs <;> simp
    have hpt : ∀ ω, (∏ c ∈ Sa, G c ω) * (∏ c ∈ Sb, G c ω) = ∏ c, G c ω ^ n c := by
      intro ω
      simp only [n, pow_add, Finset.prod_mul_distrib, hpow]
    simp_rw [hpt]
    rw [hind.integral_fun_prod_comp (f := fun c x => x ^ n c)
      (fun c => (hmeasW _).aemeasurable) (fun c => (continuous_pow _).aestronglyMeasurable)]
    by_cases hS : Sa = Sb
    · subst hS
      rw [ite_eq_left_of_eq_true _ _ (eq_self Sa), ← Fintype.prod_ite_mem Sa]
      refine Finset.prod_congr rfl fun c _ => ?_
      by_cases hc : c ∈ Sa
      · simp only [n, hc, ↓reduceIte]
        exact hm2 c
      · simp only [n, hc, ↓reduceIte]
        exact hm0 c
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hS)]
      obtain ⟨c, hc⟩ : ∃ c, ¬ (c ∈ Sa ↔ c ∈ Sb) := by
        by_contra h
        exact hS (Finset.ext fun c => not_not.mp fun hc => h ⟨c, hc⟩)
      refine Finset.prod_eq_zero (Finset.mem_univ c) ?_
      by_cases ha : c ∈ Sa
      · have hb : c ∉ Sb := fun hb => hc ⟨fun _ => hb, fun _ => ha⟩
        simp only [n, ha, hb, ↓reduceIte]
        exact hm1 c
      · have hb : c ∈ Sb := by
          by_contra hb
          exact hc ⟨fun h => absurd h ha, fun h => absurd h hb⟩
        simp only [n, ha, hb, ↓reduceIte]
        exact hm1 c
  -- labels of the cells inside each `A i` and each `B j`
  obtain ⟨ca, hca1, hca2⟩ : ∃ ca : Fin k → Option (Fin k) → (Fin k × Fin k) ⊕ (Fin k ⊕ Fin k),
      (∀ i, ca i none = Sum.inr (Sum.inl i)) ∧ (∀ i j, ca i (some j) = Sum.inl (i, j)) :=
    ⟨fun i o => o.elim (Sum.inr (Sum.inl i)) (fun j => Sum.inl (i, j)),
      fun _ => rfl, fun _ _ => rfl⟩
  obtain ⟨cb, hcb1, hcb2⟩ : ∃ cb : Fin k → Option (Fin k) → (Fin k × Fin k) ⊕ (Fin k ⊕ Fin k),
      (∀ j, cb j none = Sum.inr (Sum.inr j)) ∧ (∀ j i, cb j (some i) = Sum.inl (i, j)) :=
    ⟨fun j o => o.elim (Sum.inr (Sum.inr j)) (fun i => Sum.inl (i, j)),
      fun _ => rfl, fun _ _ => rfl⟩
  have hcaI : ∀ i i' o o', ca i o = ca i' o' → i = i' := by
    intro i i' o o' h
    cases o with
    | none =>
      cases o' with
      | none => rw [hca1, hca1] at h; cases h; rfl
      | some j' => rw [hca1, hca2] at h; cases h
    | some j =>
      cases o' with
      | none => rw [hca2, hca1] at h; cases h
      | some j' => rw [hca2, hca2] at h; cases h; rfl
  have hcbI : ∀ j j' o o', cb j o = cb j' o' → j = j' := by
    intro j j' o o' h
    cases o with
    | none =>
      cases o' with
      | none => rw [hcb1, hcb1] at h; cases h; rfl
      | some i' => rw [hcb1, hcb2] at h; cases h
    | some i =>
      cases o' with
      | none => rw [hcb2, hcb1] at h; cases h
      | some i' => rw [hcb2, hcb2] at h; cases h; rfl
  -- splitting each noise value along the cells
  have hdecA : ∀ i, W (indicatorConstLp 2 (hA i) (hAf i) (1 : ℝ)) =ᵐ[P]
      fun ω => ∑ o, G (ca i o) ω := by
    intro i
    have hsum : indicatorConstLp 2 (hA i) (hAf i) (1 : ℝ) = ∑ o, ind (ca i o) := by
      apply Lp.ext
      filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hA i) (hμs := hAf i) (c := (1 : ℝ)),
        Lp.coeFn_finsetSum (Finset.univ : Finset (Option (Fin k))) (fun o => ind (ca i o)),
        ae_all_iff.mpr fun o : Option (Fin k) =>
          indicatorConstLp_coeFn (p := 2) (hs := hcm (ca i o)) (hμs := hcf (ca i o))
            (c := (1 : ℝ))] with x h1 h2 h3
      rw [h1, h2, Finset.sum_apply]
      simp only [ind]
      simp_rw [h3]
      rw [Fintype.sum_option, hca1, hc2]
      simp_rw [hca2, hc1]
      exact indicator_one_eq_diff_add_sum (A i) B hdB x
    rw [hsum]
    exact ae_eq_sum_of_linear W hlin _ _
  have hdecB : ∀ j, W (indicatorConstLp 2 (hB j) (hBf j) (1 : ℝ)) =ᵐ[P]
      fun ω => ∑ o, G (cb j o) ω := by
    intro j
    have hsum : indicatorConstLp 2 (hB j) (hBf j) (1 : ℝ) = ∑ o, ind (cb j o) := by
      apply Lp.ext
      filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hB j) (hμs := hBf j) (c := (1 : ℝ)),
        Lp.coeFn_finsetSum (Finset.univ : Finset (Option (Fin k))) (fun o => ind (cb j o)),
        ae_all_iff.mpr fun o : Option (Fin k) =>
          indicatorConstLp_coeFn (p := 2) (hs := hcm (cb j o)) (hμs := hcf (cb j o))
            (c := (1 : ℝ))] with x h1 h2 h3
      rw [h1, h2, Finset.sum_apply]
      simp only [ind]
      simp_rw [h3]
      rw [Fintype.sum_option, hcb1, hc3]
      simp_rw [hcb2, hc1, Set.inter_comm (A _) (B j)]
      exact indicator_one_eq_diff_add_sum (B j) A hdA x
    rw [hsum]
    exact ae_eq_sum_of_linear W hlin _ _
  -- the expansion of the product of the two products
  let Sa : (Fin k → Option (Fin k)) → Finset ((Fin k × Fin k) ⊕ (Fin k ⊕ Fin k)) :=
    fun φ => Finset.univ.image fun i => ca i (φ i)
  let Sb : (Fin k → Option (Fin k)) → Finset ((Fin k × Fin k) ⊕ (Fin k ⊕ Fin k)) :=
    fun ψ => Finset.univ.image fun j => cb j (ψ j)
  have hexpand : ∀ᵐ ω ∂P,
      (∏ i, W (indicatorConstLp 2 (hA i) (hAf i) (1 : ℝ)) ω) *
        (∏ j, W (indicatorConstLp 2 (hB j) (hBf j) (1 : ℝ)) ω) =
      ∑ φ : Fin k → Option (Fin k), ∑ ψ : Fin k → Option (Fin k),
        (∏ c ∈ Sa φ, G c ω) * (∏ c ∈ Sb ψ, G c ω) := by
    filter_upwards [ae_all_iff.mpr hdecA, ae_all_iff.mpr hdecB] with ω hωA hωB
    simp_rw [hωA, hωB]
    rw [Finset.prod_univ_sum, Finset.prod_univ_sum, Fintype.piFinset_univ,
      Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun φ _ => Finset.sum_congr rfl fun ψ _ => ?_
    congr 1
    · rw [Finset.prod_image fun i _ i' _ h => hcaI i i' _ _ h]
    · rw [Finset.prod_image fun j _ j' _ h => hcbI j j' _ _ h]
  have hint : ∀ Sa' Sb' : Finset ((Fin k × Fin k) ⊕ (Fin k ⊕ Fin k)),
      Integrable (fun ω => (∏ c ∈ Sa', G c ω) * (∏ c ∈ Sb', G c ω)) P := by
    intro Sa' Sb'
    exact (memLp_fun_prod_of_forall (q := 2) Sa' G (fun c _ p hp => hmom _ p hp)
      ENNReal.ofNat_ne_top).integrable_mul
      (memLp_fun_prod_of_forall (q := 2) Sb' G (fun c _ p hp => hmom _ p hp)
        ENNReal.ofNat_ne_top)
  -- the inner product as an integral
  rw [L2.inner_def]
  have hcongr : (fun ω => inner ℝ ((hXmem.toLp _ : Lp ℝ 2 P) ω) ((hYmem.toLp _ : Lp ℝ 2 P) ω))
      =ᵐ[P] fun ω => ∑ φ : Fin k → Option (Fin k), ∑ ψ : Fin k → Option (Fin k),
        (∏ c ∈ Sa φ, G c ω) * (∏ c ∈ Sb ψ, G c ω) := by
    filter_upwards [hXmem.coeFn_toLp, hYmem.coeFn_toLp, hexpand] with ω h1 h2 h3
    rw [h1, h2, ← h3, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial]
    simp [mul_comm]
  rw [integral_congr_ae hcongr, integral_finsetSum _ fun φ _ =>
    integrable_finsetSum _ fun ψ _ => hint _ _]
  simp_rw [integral_finsetSum _ fun ψ _ => hint _ _, hcore]
  -- only the pairs coming from a permutation survive
  rw [← Finset.sum_product' (f := fun φ ψ => if Sa φ = Sb ψ then ∏ c ∈ Sa φ, μ.real (cell c)
    else 0), ← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun σ _ => ((fun i => some (σ i)), (fun j => some (σ⁻¹ j))))
    ?_ ?_ ?_ ?_
  · intro σ _
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
    ext c
    simp only [Sa, Sb, Finset.mem_image, Finset.mem_univ, true_and, hca2, hcb2]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨σ i, by simp⟩
    · rintro ⟨j, rfl⟩
      exact ⟨σ⁻¹ j, by simp⟩
  · intro σ _ τ _ h
    refine Equiv.ext fun i => ?_
    have := congrFun (congrArg Prod.fst h) i
    simpa using this
  · rintro ⟨φ, ψ⟩ hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp
    have hmatch : ∀ i, ∃ j, φ i = some j ∧ ψ j = some i := by
      intro i
      have hmem : ca i (φ i) ∈ Sb ψ := by
        rw [← hp]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
      obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hmem
      cases hφ : φ i with
      | none =>
        rw [hφ, hca1] at hj
        cases hψ : ψ j with
        | none => rw [hψ, hcb1] at hj; simp at hj
        | some i' => rw [hψ, hcb2] at hj; simp at hj
      | some j' =>
        rw [hφ, hca2] at hj
        cases hψ : ψ j with
        | none => rw [hψ, hcb1] at hj; simp at hj
        | some i' =>
          rw [hψ, hcb2] at hj
          simp only [Sum.inl.injEq, Prod.mk.injEq] at hj
          obtain ⟨rfl, rfl⟩ := hj
          exact ⟨_, rfl, hψ⟩
    choose s hs using hmatch
    have hsinj : Function.Injective s := by
      intro i i' h
      have h1 := (hs i).2
      have h2 := (hs i').2
      rw [h] at h1
      rw [h1] at h2
      exact Option.some_injective _ h2
    let σ : Equiv.Perm (Fin k) := Equiv.ofBijective s (Finite.injective_iff_bijective.mp hsinj)
    refine ⟨σ, Finset.mem_univ _, ?_⟩
    have hφ : (fun i => some (σ i)) = φ := funext fun i => ((hs i).1).symm
    have hψ : (fun j => some (σ⁻¹ j)) = ψ := by
      funext j
      have hj : s (σ⁻¹ j) = j := σ.apply_symm_apply j
      have := (hs (σ⁻¹ j)).2
      rw [hj] at this
      exact this.symm
    rw [hφ, hψ]
  · intro σ _
    simp only [Sa]
    rw [Finset.prod_image fun i _ i' _ h => hcaI i i' _ _ h]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [hca2, hc1]

end GaussianAnalysis
end
