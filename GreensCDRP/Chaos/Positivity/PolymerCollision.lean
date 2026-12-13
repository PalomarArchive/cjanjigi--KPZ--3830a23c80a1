module

public import GreensCDRP.Chaos.Positivity.PolymerObjects
public import Mathlib.Data.Nat.Choose.Basic
import GreensCDRP.Chaos.Positivity.PolymerCells
import GreensCDRP.Chaos.Positivity.PolymerBridges
import RandomWalk.Counting
import Mathlib.Tactic

/-! # Polymer kernel norms and bridge overlaps

Discrete approximation for the moment input cited in `lem:mombd`.
-/

open MeasureTheory RandomWalk
open scoped BigOperators ENNReal

@[expose] public section

namespace GreensCDRP

/-- Every polymer site is at a time at least one. -/
private theorem one_le_of_mem_polymerIndices {n : ℕ} {j : ℕ × ℤ} (hj : j ∈ polymerIndices n) :
    1 ≤ j.1 := by
  simp only [polymerIndices, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image] at hj
  obtain ⟨i, ⟨hi1, -⟩, z, -, rfl⟩ := hj
  exact hi1

/-- The guarded site tuples visited by two bridges correspond to the `k`-subsets of their
interior collision times. -/
private theorem card_visit_eq_choose (n k : ℕ) {e f : Fin (polymerLength n) → Bool}
    (he : e ∈ walkBridges (polymerLength n)) :
    (Finset.univ.filter (fun a : Fin k → ↥(polymerIndices n) =>
      ((∀ j, (a j).val.1 < polymerLength n) ∧ StrictMono (fun j => (a j).val.1)) ∧
        ((∀ j, walkPosition e (a j).val.1 = (a j).val.2) ∧
          (∀ j, walkPosition f (a j).val.1 = (a j).val.2)))).card =
      Nat.choose (polymerInteriorOverlap n e f) k := by
  classical
  unfold polymerInteriorOverlap
  rw [← Finset.card_powersetCard]
  refine Finset.card_bij (fun a _ => Finset.univ.image (fun j => (a j).val.1)) ?_ ?_ ?_
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    obtain ⟨⟨hlt, hmono⟩, hve, hvf⟩ := ha
    rw [Finset.mem_powersetCard]
    refine ⟨?_, ?_⟩
    · intro i hi
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at hi
      obtain ⟨j, rfl⟩ := hi
      have h1 : 1 ≤ (a j).val.1 := one_le_of_mem_polymerIndices (a j).property
      have h2 := hlt j
      simp only [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨h1, by omega⟩, by rw [hve j, hvf j]⟩
    · rw [Finset.card_image_of_injective _ hmono.injective, Finset.card_univ, Fintype.card_fin]
  · intro a ha a' ha' heq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ha'
    have hs : (Finset.univ.image (fun j => (a j).val.1)).card = k := by
      rw [Finset.card_image_of_injective _ ha.1.2.injective, Finset.card_univ, Fintype.card_fin]
    have h1 := Finset.orderEmbOfFin_unique hs (f := fun j => (a j).val.1)
      (fun x => Finset.mem_image_of_mem _ (Finset.mem_univ x)) ha.1.2
    have h2 := Finset.orderEmbOfFin_unique hs (f := fun j => (a' j).val.1)
      (fun x => heq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ x)) ha'.1.2
    funext j
    apply Subtype.ext
    have ht : (a j).val.1 = (a' j).val.1 := congrFun (h1.trans h2.symm) j
    apply Prod.ext ht
    rw [← ha.2.1 j, ← ha'.2.1 j, ht]
  · intro s hs
    rw [Finset.mem_powersetCard] at hs
    obtain ⟨hsub, hcard⟩ := hs
    have htD : ∀ j, s.orderEmbOfFin hcard j ∈ (Finset.Icc 1 (polymerLength n - 1)).filter
        (fun i => walkPosition e i = walkPosition f i) :=
      fun j => hsub (Finset.orderEmbOfFin_mem s hcard j)
    have hmem : ∀ j, (s.orderEmbOfFin hcard j, walkPosition e (s.orderEmbOfFin hcard j)) ∈
        polymerIndices n := by
      intro j
      have := htD j
      simp only [Finset.mem_filter, Finset.mem_Icc] at this
      exact mem_polymerIndices_of_mem_walkBridges he this.1.1 (by omega)
    refine ⟨fun j => ⟨(s.orderEmbOfFin hcard j, walkPosition e (s.orderEmbOfFin hcard j)),
      hmem j⟩, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨⟨fun j => ?_, (s.orderEmbOfFin hcard).strictMono⟩, fun _ => trivial, fun j => ?_⟩
      · have := htD j
        simp only [Finset.mem_filter, Finset.mem_Icc] at this
        have hN : 2 ≤ polymerLength n := by unfold polymerLength; omega
        omega
      · have := htD j
        simp only [Finset.mem_filter] at this
        exact this.2.symm
    · exact Finset.image_orderEmbOfFin_univ s hcard

/-- The sum of the squared visit probabilities over the guarded site tuples is the bridge-pair
average of `choose (L*) k`. -/
private theorem sum_walkVisitProbability_sq (n k : ℕ) :
    (∑ a : Fin k → ↥(polymerIndices n),
      if (∀ j, (a j).val.1 < polymerLength n) ∧ StrictMono (fun j => (a j).val.1) then
        walkVisitProbability (polymerLength n) k (fun j => (a j).val.1)
          (fun j => (a j).val.2) ^ 2
      else 0) =
    𝔼 e ∈ walkBridges (polymerLength n), 𝔼 f ∈ walkBridges (polymerLength n),
      (Nat.choose (polymerInteriorOverlap n e f) k : ℝ) := by
  classical
  have h1 : ∀ a : Fin k → ↥(polymerIndices n),
      (if (∀ j, (a j).val.1 < polymerLength n) ∧ StrictMono (fun j => (a j).val.1) then
        walkVisitProbability (polymerLength n) k (fun j => (a j).val.1)
          (fun j => (a j).val.2) ^ 2
      else 0) =
      (∑ e ∈ walkBridges (polymerLength n), ∑ f ∈ walkBridges (polymerLength n),
        if ((∀ j, (a j).val.1 < polymerLength n) ∧ StrictMono (fun j => (a j).val.1)) ∧
          ((∀ j, walkPosition e (a j).val.1 = (a j).val.2) ∧
            (∀ j, walkPosition f (a j).val.1 = (a j).val.2)) then (1 : ℝ) else 0) /
        ((walkBridges (polymerLength n)).card : ℝ) ^ 2 := by
    intro a
    by_cases hG : (∀ j, (a j).val.1 < polymerLength n) ∧ StrictMono (fun j => (a j).val.1)
    · rw [ite_eq_left hG, walkVisitProbability_eq_card_div _ _ _ _ hG.2.monotone
        (fun j => (hG.1 j).le), div_pow]
      congr 1
      rw [sq, ← Finset.sum_boole, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl (fun e _ => Finset.sum_congr rfl (fun f _ => ?_))
      by_cases hve : ∀ j, walkPosition e (a j).val.1 = (a j).val.2 <;>
        by_cases hvf : ∀ j, walkPosition f (a j).val.1 = (a j).val.2 <;> simp [hG, hve, hvf]
    · rw [ite_eq_right hG]
      simp [hG]
  rw [Finset.sum_congr rfl (fun a _ => h1 a), ← Finset.sum_div, Finset.sum_comm,
    Finset.sum_congr rfl (fun e _ => Finset.sum_comm)]
  rw [Finset.sum_congr rfl (fun e he => Finset.sum_congr rfl (fun f _ => by
    rw [Finset.sum_boole, card_visit_eq_choose n k he]))]
  rw [Finset.expect_eq_sum_div_card]
  simp_rw [Finset.expect_eq_sum_div_card]
  rw [← Finset.sum_div, div_div, sq]

/-- The product of the cell indicators is the indicator of the product cell. -/
private theorem prod_indicator_eq_indicator_pi (k : ℕ) (t : Fin k → Set (ℝ × ℝ))
    (q : Fin k → ℝ × ℝ) :
    ∏ j, (t j).indicator (fun _ => (1 : ℝ)) (q j) = (Set.univ.pi t).indicator 1 q := by
  rw [← Finset.coe_univ, Set.indicator_pi_one_apply]
  rfl

/-- For positive order the kernel is the guarded sum of product-cell indicators. -/
private theorem polymerKernel_eq_sum (n k : ℕ) (τ : ℝ) (hk : k ≠ 0) :
    polymerKernel n k τ = fun q => ∑ a : Fin k → ↥(polymerIndices n),
      if (∀ j, (a j).val.1 < polymerLength n) ∧ StrictMono (fun j => (a j).val.1) then
        walkVisitProbability (polymerLength n) k (fun j => (a j).val.1) (fun j => (a j).val.2) /
          (2 * Real.sqrt (polymerMesh n τ)) ^ k *
            (Set.univ.pi (fun j => polymerCell n τ (a j).val)).indicator 1 q
      else 0 := by
  classical
  unfold polymerKernel
  rw [ite_eq_right hk]
  funext q
  refine Finset.sum_congr rfl (fun a _ => ?_)
  split_ifs <;> simp only [prod_indicator_eq_indicator_pi]

private theorem polymerMesh_pos' {n : ℕ} {τ : ℝ} (hτ : 0 < τ) : 0 < polymerMesh n τ := by
  unfold polymerMesh polymerLength
  positivity

/-- The squared kernel norm counts common visits of two bridges, in the discrete
approximation for `lem:mombd`. -/
theorem polymerKernel_norm_eq_overlap :
    ∀ (n k : ℕ) (τ : ℝ), 0 < τ →
      (eLpNorm (polymerKernel n k τ) 2 volume).toReal ^ 2 =
        (Real.sqrt (polymerMesh n τ) / 2) ^ k *
          (𝔼 e ∈ walkBridges (polymerLength n), 𝔼 f ∈ walkBridges (polymerLength n),
            (Nat.choose (polymerInteriorOverlap n e f) k : ℝ)) := by
  intro n k τ hτ
  classical
  have hne := walkBridges_nonempty (even_polymerLength n)
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · -- Order zero: the kernel is the constant `1` on a one-point space of mass one.
    have hK : polymerKernel n 0 τ = fun _ => 1 := by
      unfold polymerKernel
      simp
    have hvol : (volume : Measure (Fin 0 → ℝ × ℝ)) Set.univ = 1 := by
      rw [← Set.pi_univ, volume_pi_pi]
      simp
    have hμ : (volume : Measure (Fin 0 → ℝ × ℝ)) ≠ 0 := by
      intro h
      rw [h] at hvol
      simp at hvol
    rw [hK, eLpNorm_const _ two_ne_zero hμ, hvol]
    simp [Finset.expect_const hne]
  · have hε : 0 < polymerMesh n τ := polymerMesh_pos' hτ
    have hs : 0 < Real.sqrt (polymerMesh n τ) := Real.sqrt_pos.2 hε
    have hv : polymerCellVolume n τ = 2 * Real.sqrt (polymerMesh n τ) ^ 3 := by
      unfold polymerCellVolume
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hε, Real.rpow_one,
        ← Real.sqrt_eq_rpow]
      nth_rewrite 1 [← Real.sq_sqrt hε.le]
      ring
    have hv0 : 0 ≤ polymerCellVolume n τ := by rw [hv]; positivity
    -- The kernel as a sum of disjointly supported product-cell indicators.
    set d : (Fin k → ↥(polymerIndices n)) → ℝ := fun a =>
      if (∀ j, (a j).val.1 < polymerLength n) ∧ StrictMono (fun j => (a j).val.1) then
        walkVisitProbability (polymerLength n) k (fun j => (a j).val.1)
          (fun j => (a j).val.2) / (2 * Real.sqrt (polymerMesh n τ)) ^ k
      else 0 with hd
    set S : (Fin k → ↥(polymerIndices n)) → Set (Fin k → ℝ × ℝ) := fun a =>
      Set.univ.pi (fun j => polymerCell n τ (a j).val) with hSdef
    have hSm : ∀ a, MeasurableSet (S a) := fun a =>
      MeasurableSet.univ_pi (fun j => measurableSet_polymerCell n τ _)
    have hSv : ∀ a, volume (S a) = ENNReal.ofReal (polymerCellVolume n τ) ^ k := by
      intro a
      simp only [hSdef]
      rw [volume_pi_pi]
      simp only [volume_polymerCell n τ hτ, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
    have hSf : ∀ a, volume (S a) ≠ ∞ := fun a => by
      rw [hSv a]
      exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top
    have hK : polymerKernel n k τ = fun q => ∑ a, d a * (S a).indicator 1 q := by
      rw [polymerKernel_eq_sum n k τ hk.ne']
      funext q
      refine Finset.sum_congr rfl (fun a _ => ?_)
      simp only [hd, hSdef, ite_mul, zero_mul]
    have hmem : MemLp (polymerKernel n k τ) 2 volume := by
      rw [hK]
      refine memLp_finsetSum Finset.univ (fun a _ => ?_)
      exact (memLp_indicator_const 2 (hSm a) (1 : ℝ) (Or.inr (hSf a))).const_mul (d a)
    have hsq : ∀ q, polymerKernel n k τ q ^ 2 = ∑ a, d a ^ 2 * (S a).indicator 1 q := by
      intro q
      rw [hK, sq, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [Finset.sum_eq_single a]
      · by_cases hq : q ∈ S a <;> simp [hq, sq]
      · intro b _ hba
        by_cases hqa : q ∈ S a
        · have hqb : q ∉ S b := fun hqb =>
            Set.disjoint_left.1 (disjoint_pi_polymerCell hτ (Ne.symm hba)) hqa hqb
          simp [hqb]
        · simp [hqa]
      · intro h
        exact absurd (Finset.mem_univ a) h
    have hint : ∫ q, polymerKernel n k τ q ^ 2 =
        ∑ a, d a ^ 2 * polymerCellVolume n τ ^ k := by
      simp_rw [hsq]
      rw [integral_finsetSum]
      · refine Finset.sum_congr rfl (fun a _ => ?_)
        rw [integral_const_mul, integral_indicator_one (hSm a), measureReal_def, hSv a,
          ENNReal.toReal_pow, ENNReal.toReal_ofReal hv0]
      · intro a _
        exact (memLp_one_iff_integrable.1
          (memLp_indicator_const 1 (hSm a) (1 : ℝ) (Or.inr (hSf a)))).const_mul _
    have hnorm : (eLpNorm (polymerKernel n k τ) 2 volume).toReal ^ 2 =
        ∫ q, polymerKernel n k τ q ^ 2 := by
      rw [hmem.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
      have h0 : 0 ≤ ∫ q, ‖polymerKernel n k τ q‖ ^ (2 : ℝ≥0∞).toReal :=
        integral_nonneg (fun q => by positivity)
      rw [ENNReal.toReal_ofReal (by positivity)]
      have h2 := Real.rpow_inv_natCast_pow h0 (n := 2) two_ne_zero
      simp only [ENNReal.toReal_ofNat, Nat.cast_ofNat] at h2 ⊢
      rw [h2]
      refine integral_congr_ae (Filter.Eventually.of_forall (fun q => ?_))
      simp only [Real.norm_eq_abs, Real.rpow_two, sq_abs]
    rw [hnorm, hint, ← sum_walkVisitProbability_sq n k, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    simp only [hd]
    split_ifs
    · rw [hv, div_pow (Real.sqrt (polymerMesh n τ)) 2 k]
      field_simp
      ring
    · simp

/-- The overlap generating polynomial is the sum of the squared chaos-kernel norms,
as used in the discrete approximation for `lem:mombd`. -/
theorem polymerOverlap_generating_polynomial :
    ∀ (n : ℕ) (τ v : ℝ), 0 < τ → 0 ≤ v →
      (𝔼 e ∈ walkBridges (polymerLength n), 𝔼 f ∈ walkBridges (polymerLength n),
        (1 + v) ^ polymerInteriorOverlap n e f) =
      ∑ k ∈ Finset.range (polymerLength n),
        (2 * v / Real.sqrt (polymerMesh n τ)) ^ k *
          (eLpNorm (polymerKernel n k τ) 2 volume).toReal ^ 2 := by
  intro n τ v hτ _
  have hs : 0 < Real.sqrt (polymerMesh n τ) := Real.sqrt_pos.2 (polymerMesh_pos' hτ)
  have hcoef : ∀ k : ℕ, (2 * v / Real.sqrt (polymerMesh n τ)) ^ k *
      (Real.sqrt (polymerMesh n τ) / 2) ^ k = v ^ k := by
    intro k
    rw [← mul_pow]
    congr 1
    field_simp
  have hpoint : ∀ e f : Fin (polymerLength n) → Bool,
      (1 + v) ^ polymerInteriorOverlap n e f = ∑ k ∈ Finset.range (polymerLength n),
        v ^ k * (Nat.choose (polymerInteriorOverlap n e f) k : ℝ) := by
    intro e f
    have hL : polymerInteriorOverlap n e f + 1 ≤ polymerLength n := by
      unfold polymerInteriorOverlap
      have := Finset.card_filter_le (Finset.Icc 1 (polymerLength n - 1))
        (fun i => walkPosition e i = walkPosition f i)
      rw [Nat.card_Icc] at this
      have hN : 2 ≤ polymerLength n := by unfold polymerLength; omega
      omega
    rw [add_comm, add_pow]
    simp only [one_pow, mul_one]
    refine Finset.sum_subset (Finset.range_subset_range.2 hL) (fun k _ hk' => ?_)
    rw [Finset.mem_range, not_lt] at hk'
    rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero]
  simp_rw [polymerKernel_norm_eq_overlap n _ τ hτ, ← mul_assoc, hcoef, hpoint]
  simp_rw [Finset.expect_sum_comm, Finset.mul_expect]

end GreensCDRP

end
