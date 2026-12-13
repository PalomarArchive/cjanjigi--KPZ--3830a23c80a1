module

public import GreensCDRP.Chaos.Positivity.PolymerCells
import GreensCDRP.Chaos.Positivity.PolymerBridges
import RandomWalk.Counting
import Mathlib.Tactic

/-! # Product cells and norm identities

Discrete approximation used for the moment input in `lem:mombd`; the limiting kernel is
the kernel of `eq:SHEchaos`.
-/

@[expose] public section

open MeasureTheory Filter Topology RandomWalk Classical
open scoped BigOperators ENNReal

namespace GreensCDRP.PolymerKernelLimit

/-- The visit probability of the site tuple `a`. Auxiliary to `lem:mombd`. -/
noncomputable def siteVisitProbability (n K : ℕ) (a : Fin K → ↥(polymerIndices n)) : ℝ :=
  walkVisitProbability (polymerLength n) K (fun j => (a j).val.1) (fun j => (a j).val.2)

/-- The guard of the kernel: times below `N`, strictly increasing. Auxiliary to `lem:mombd`. -/
def IsChronologicalTuple (n K : ℕ) (a : Fin K → ↥(polymerIndices n)) : Prop :=
  (∀ j, (a j).val.1 < polymerLength n) ∧ StrictMono (fun j => (a j).val.1)

/-- The times `0, i_1, …, i_K, N`. Auxiliary to `lem:mombd`. -/
def paddedTimes (n K : ℕ) (a : Fin K → ↥(polymerIndices n)) : Fin (K + 2) → ℕ :=
  Fin.cons 0 (Fin.snoc (fun j => (a j).val.1) (polymerLength n))

/-- The sites `0, z_1, …, z_K, 0`. Auxiliary to `lem:mombd`. -/
def paddedSites (n K : ℕ) (a : Fin K → ↥(polymerIndices n)) : Fin (K + 2) → ℤ :=
  Fin.cons 0 (Fin.snoc (fun j => (a j).val.2) 0)

/-- Every gap, including the two end gaps, has at least two steps. Auxiliary to `lem:mombd`. -/
def HasNoUnitGap (n K : ℕ) (a : Fin K → ↥(polymerIndices n)) : Prop :=
  ∀ j : Fin (K + 1), paddedTimes n K a j.castSucc + 2 ≤ paddedTimes n K a j.succ

/-- The product cell of a site tuple. Auxiliary to `lem:mombd`. -/
def productCell (n K : ℕ) (τ : ℝ) (a : Fin K → ↥(polymerIndices n)) :
    Set (Fin K → ℝ × ℝ) :=
  Set.univ.pi (fun j => polymerCell n τ (a j).val)

/-- The part of the kernel carried by the site tuples satisfying `S`. Auxiliary to `lem:mombd`. -/
noncomputable def kernelPart (n K : ℕ) (τ : ℝ) (S : (Fin K → ↥(polymerIndices n)) → Prop)
    (q : Fin K → ℝ × ℝ) : ℝ :=
  ∑ a, (if S a then siteVisitProbability n K a / (2 * Real.sqrt (polymerMesh n τ)) ^ K else 0) *
    (productCell n K τ a).indicator 1 q

/-! #### Basic facts -/

/-- The discrete time mesh is positive at positive duration; auxiliary to `lem:mombd`. -/
theorem mesh_pos {n : ℕ} {τ : ℝ} (hτ : 0 < τ) : 0 < polymerMesh n τ := by
  unfold polymerMesh polymerLength
  positivity

/-- The number of steps times the mesh equals the duration; auxiliary to `lem:mombd`. -/
theorem length_mul_mesh (n : ℕ) (τ : ℝ) :
    (polymerLength n : ℝ) * polymerMesh n τ = τ := by
  unfold polymerMesh polymerLength
  field_simp

/-- Every reachable polymer site has positive time index; auxiliary to `lem:mombd`. -/
theorem one_le_of_mem {n : ℕ} {j : ℕ × ℤ} (hj : j ∈ polymerIndices n) :
    1 ≤ j.1 := by
  simp only [polymerIndices, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image] at hj
  obtain ⟨i, ⟨hi1, -⟩, z, -, rfl⟩ := hj
  exact hi1

/-- Every polymer bridge has at least two steps; auxiliary to `lem:mombd`. -/
theorem two_le_length (n : ℕ) : 2 ≤ polymerLength n := by
  unfold polymerLength; omega

/-- The probability of visiting a site tuple is nonnegative; auxiliary to `lem:mombd`. -/
theorem siteVisitProbability_nonneg (n K : ℕ) (a : Fin K → ↥(polymerIndices n)) :
    0 ≤ siteVisitProbability n K a := by
  unfold siteVisitProbability walkVisitProbability
  refine div_nonneg (Finset.prod_nonneg fun _ _ => ?_) ?_ <;>
    (unfold walkProbability; positivity)

private theorem productCell_measurable (n K : ℕ) (τ : ℝ) (a : Fin K → ↥(polymerIndices n)) :
    MeasurableSet (productCell n K τ a) :=
  MeasurableSet.univ_pi (fun _ => measurableSet_polymerCell n τ _)

private theorem productCell_volume {n : ℕ} (K : ℕ) {τ : ℝ} (hτ : 0 < τ)
    (a : Fin K → ↥(polymerIndices n)) :
    volume (productCell n K τ a) = ENNReal.ofReal (polymerCellVolume n τ) ^ K := by
  unfold productCell
  rw [volume_pi_pi]
  simp only [volume_polymerCell n τ hτ, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private theorem cellVolume_eq {n : ℕ} {τ : ℝ} (hτ : 0 < τ) :
    polymerCellVolume n τ = 2 * Real.sqrt (polymerMesh n τ) ^ 3 := by
  have hε := mesh_pos (n := n) hτ
  unfold polymerCellVolume
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hε, Real.rpow_one,
    ← Real.sqrt_eq_rpow]
  nth_rewrite 1 [← Real.sq_sqrt hε.le]
  ring

/-- For positive order the kernel is the guarded cell sum. Auxiliary to `lem:mombd`. -/
theorem kernel_eq_kernelPart (n K : ℕ) (τ : ℝ) (hK : K ≠ 0) :
    polymerKernel n K τ = kernelPart n K τ (IsChronologicalTuple n K) := by
  unfold polymerKernel
  rw [ite_eq_right hK]
  funext q
  unfold kernelPart
  refine Finset.sum_congr rfl (fun a _ => ?_)
  have hprod : ∏ j : Fin K, (polymerCell n τ (a j).val).indicator (fun _ => (1 : ℝ)) (q j) =
      (productCell n K τ a).indicator 1 q := by
    unfold productCell
    rw [← Finset.coe_univ, Set.indicator_pi_one_apply]
    rfl
  unfold IsChronologicalTuple siteVisitProbability
  split_ifs <;> simp only [hprod, zero_mul]

/-- Every selected part of the cell kernel is measurable; auxiliary to `lem:mombd`. -/
theorem kernelPart_measurable (n K : ℕ) (τ : ℝ)
    (S : (Fin K → ↥(polymerIndices n)) → Prop) : Measurable (kernelPart n K τ S) := by
  unfold kernelPart
  exact Finset.measurable_sum _ (fun a _ =>
    (measurable_one.indicator (productCell_measurable n K τ a)).const_mul _)

/-- The squared L² seminorm is the integral of the squared norm; auxiliary to `lem:mombd`. -/
theorem eLpNorm_sq {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    (hf : AEStronglyMeasurable f μ) : eLpNorm f 2 μ ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ := by
  have h := eLpNorm_nnreal_pow_eq_lintegral (p := 2) (by norm_num) hf
  simp only [NNReal.coe_ofNat, ENNReal.rpow_two] at h
  exact_mod_cast h

/-- The squared norm of a cell sum. -/
private theorem lintegral_kernelPart_sq {n K : ℕ} {τ : ℝ} (hτ : 0 < τ)
    (e : (Fin K → ↥(polymerIndices n)) → ℝ) :
    ∫⁻ q, ‖∑ a, e a * (productCell n K τ a).indicator 1 q‖ₑ ^ 2 =
      ∑ a, ENNReal.ofReal (e a ^ 2) * ENNReal.ofReal (polymerCellVolume n τ) ^ K := by
  have hpt : ∀ q, ‖∑ a, e a * (productCell n K τ a).indicator 1 q‖ₑ ^ 2 =
      ∑ a, (productCell n K τ a).indicator (fun _ => ENNReal.ofReal (e a ^ 2)) q := by
    intro q
    by_cases hq : ∃ a, q ∈ productCell n K τ a
    · obtain ⟨a, ha⟩ := hq
      have hoff : ∀ b, b ≠ a → q ∉ productCell n K τ b := fun b hb hqb =>
        Set.disjoint_left.1 (disjoint_pi_polymerCell hτ hb) hqb ha
      rw [Finset.sum_eq_single a (fun b _ hb => by simp [hoff b hb]) (by simp),
        Finset.sum_eq_single a (fun b _ hb => by simp [hoff b hb]) (by simp)]
      simp only [Set.indicator_of_mem ha, Pi.one_apply, mul_one]
      rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
    · simp only [not_exists] at hq
      simp [hq]
  simp_rw [hpt]
  rw [lintegral_finsetSum _ (fun a _ =>
    (measurable_const.indicator (productCell_measurable n K τ a)))]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [lintegral_indicator_const (productCell_measurable n K τ a), productCell_volume K hτ a]

/-- The squared norm of the part of the kernel carried by `S`. Auxiliary to `lem:mombd`. -/
theorem eLpNorm_kernelPart_sq {n K : ℕ} {τ : ℝ} (hτ : 0 < τ)
    (S : (Fin K → ↥(polymerIndices n)) → Prop) :
    eLpNorm (kernelPart n K τ S) 2 volume ^ 2 =
      ENNReal.ofReal ((Real.sqrt (polymerMesh n τ) / 2) ^ K *
        ∑ a, if S a then siteVisitProbability n K a ^ 2 else 0) := by
  have hs : 0 < Real.sqrt (polymerMesh n τ) := Real.sqrt_pos.2 (mesh_pos hτ)
  rw [eLpNorm_sq (kernelPart_measurable n K τ S).aestronglyMeasurable]
  unfold kernelPart
  rw [lintegral_kernelPart_sq hτ, Finset.mul_sum,
    ENNReal.ofReal_sum_of_nonneg (fun a _ => by split_ifs <;> positivity)]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [← ENNReal.ofReal_pow (by rw [cellVolume_eq hτ]; positivity),
    ← ENNReal.ofReal_mul (sq_nonneg _), cellVolume_eq hτ]
  congr 1
  split_ifs
  · rw [div_pow (Real.sqrt (polymerMesh n τ)) 2 K]
    field_simp
    ring
  · simp

/-! #### Padded site coordinates and evaluation on cells -/

/-- The padded time tuple starts at zero; auxiliary to `lem:mombd`. -/
theorem paddedTimes_zero (n K : ℕ) (a : Fin K → ↥(polymerIndices n)) :
    paddedTimes n K a 0 = 0 := rfl

/-- An interior padded time is the time of its site; auxiliary to `lem:mombd`. -/
theorem paddedTimes_inner (n K : ℕ) (a : Fin K → ↥(polymerIndices n)) (j : Fin K) :
    paddedTimes n K a j.castSucc.succ = (a j).val.1 := by
  simp [paddedTimes]

/-- The padded time tuple ends at the bridge length; auxiliary to `lem:mombd`. -/
theorem paddedTimes_last (n K : ℕ) (a : Fin K → ↥(polymerIndices n)) :
    paddedTimes n K a (Fin.last (K + 1)) = polymerLength n := by
  rw [← Fin.succ_last]
  simp [paddedTimes]

/-- The successor of the last interior index is the terminal time; auxiliary to `lem:mombd`. -/
theorem paddedTimes_last' (n K : ℕ) (a : Fin K → ↥(polymerIndices n)) :
    paddedTimes n K a (Fin.last K).succ = polymerLength n := by
  simp [paddedTimes]

/-- The padded site tuple starts at zero; auxiliary to `lem:mombd`. -/
theorem paddedSites_zero (n K : ℕ) (a : Fin K → ↥(polymerIndices n)) :
    paddedSites n K a 0 = 0 := rfl

/-- An interior padded site is the space coordinate of its site; auxiliary to `lem:mombd`. -/
theorem paddedSites_inner (n K : ℕ) (a : Fin K → ↥(polymerIndices n)) (j : Fin K) :
    paddedSites n K a j.castSucc.succ = (a j).val.2 := by
  simp [paddedSites]

/-- The padded site tuple ends at zero; auxiliary to `lem:mombd`. -/
theorem paddedSites_last' (n K : ℕ) (a : Fin K → ↥(polymerIndices n)) :
    paddedSites n K a (Fin.last K).succ = 0 := by
  simp [paddedSites]

/-- On a product cell only its own coefficient contributes; auxiliary to `lem:mombd`. -/
theorem kernelPart_eval {n K : ℕ} {τ : ℝ} (hτ : 0 < τ)
    (S : (Fin K → ↥(polymerIndices n)) → Prop) {a : Fin K → ↥(polymerIndices n)}
    {q : Fin K → ℝ × ℝ} (hq : q ∈ productCell n K τ a) :
    kernelPart n K τ S q =
      if S a then siteVisitProbability n K a / (2 * Real.sqrt (polymerMesh n τ)) ^ K else 0 := by
  unfold kernelPart
  rw [Finset.sum_eq_single a]
  · rw [Set.indicator_of_mem hq, Pi.one_apply, mul_one]
  · intro b _ hb
    have : q ∉ productCell n K τ b := fun hqb =>
      Set.disjoint_left.1 (disjoint_pi_polymerCell hτ hb) hqb hq
    rw [Set.indicator_of_notMem this, mul_zero]
  · intro h; exact absurd (Finset.mem_univ a) h

/-- A selected kernel part vanishes outside its selected cells; auxiliary to `lem:mombd`. -/
theorem kernelPart_eval_zero {n K : ℕ} {τ : ℝ} (S : (Fin K → ↥(polymerIndices n)) → Prop)
    {q : Fin K → ℝ × ℝ} (hq : ∀ a, S a → q ∉ productCell n K τ a) : kernelPart n K τ S q = 0 := by
  unfold kernelPart
  refine Finset.sum_eq_zero (fun a _ => ?_)
  by_cases hS : S a
  · rw [Set.indicator_of_notMem (hq a hS), mul_zero]
  · rw [ite_eq_right hS, zero_mul]

/-- A good tuple is guarded. Auxiliary to `lem:mombd`. -/
theorem HasNoUnitGap_IsChronologicalTuple {n K : ℕ} {a : Fin K → ↥(polymerIndices n)} (h : HasNoUnitGap n K a) :
    IsChronologicalTuple n K a := by
  have hmono : StrictMono (paddedTimes n K a) :=
    Fin.strictMono_iff_lt_succ.2 (fun j => by have := h j; omega)
  refine ⟨fun j => ?_, fun j j' hjj' => ?_⟩
  · have h1 := hmono (show j.castSucc.succ < (Fin.last K).succ from
      Fin.succ_lt_succ_iff.2 (Fin.castSucc_lt_last j))
    rwa [paddedTimes_inner, paddedTimes_last'] at h1
  · have h1 := hmono (show j.castSucc.succ < j'.castSucc.succ from
      Fin.succ_lt_succ_iff.2 (Fin.castSucc_lt_castSucc_iff.2 hjj'))
    rwa [paddedTimes_inner, paddedTimes_inner] at h1

/-! #### Order zero and the full kernel norm -/

/-- At order zero the sum of the squared visit probabilities is `1`. Auxiliary to `lem:mombd`. -/
theorem kernelPart_zero (n : ℕ) :
    (∑ a : Fin 0 → ↥(polymerIndices n), if IsChronologicalTuple n 0 a then siteVisitProbability n 0 a ^ 2 else 0) = 1 := by
  rw [Fintype.sum_unique]
  have hg : IsChronologicalTuple n 0 default := ⟨fun j => j.elim0, fun j => j.elim0⟩
  rw [ite_eq_left hg]
  have hD := walkProbability_zero_pos (even_polymerLength n)
  unfold siteVisitProbability walkVisitProbability
  simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one]
  have h1 : (Fin.cons 0 (Fin.snoc (fun j : Fin 0 => ((default : Fin 0 → ↥(polymerIndices n))
      j).val.1) (polymerLength n)) : Fin 2 → ℕ) (Fin.succ 0) = polymerLength n := rfl
  have h2 : (Fin.cons 0 (Fin.snoc (fun j : Fin 0 => ((default : Fin 0 → ↥(polymerIndices n))
      j).val.2) 0) : Fin 2 → ℤ) (Fin.succ 0) = 0 := rfl
  rw [h1, h2]
  simp only [Fin.castSucc_zero, Fin.cons_zero, Nat.sub_zero, sub_zero]
  rw [div_self hD.ne', one_pow]

/-- The squared norm of the kernel of any order. Auxiliary to `lem:mombd`. -/
theorem norm_formula {n : ℕ} {τ : ℝ} (hτ : 0 < τ) (K : ℕ) :
    eLpNorm (polymerKernel n K τ) 2 volume ^ 2 =
      ENNReal.ofReal ((Real.sqrt (polymerMesh n τ) / 2) ^ K *
        ∑ a : Fin K → ↥(polymerIndices n), if IsChronologicalTuple n K a then siteVisitProbability n K a ^ 2 else 0) := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · have hK0 : polymerKernel n 0 τ = fun _ => 1 := by
      unfold polymerKernel
      simp
    have hvol : (volume : Measure (Fin 0 → ℝ × ℝ)) Set.univ = 1 := by
      rw [← Set.pi_univ, volume_pi_pi]
      simp
    have hμ : (volume : Measure (Fin 0 → ℝ × ℝ)) ≠ 0 := by
      intro h
      rw [h] at hvol
      simp at hvol
    rw [hK0, eLpNorm_const _ two_ne_zero hμ, hvol, kernelPart_zero]
    simp
  · rw [kernel_eq_kernelPart n K τ hK.ne', eLpNorm_kernelPart_sq hτ]

/-- The kernel is the sum of its good and bad parts. Auxiliary to `lem:mombd`. -/
theorem kernelPart_split (n K : ℕ) (τ : ℝ) (q : Fin K → ℝ × ℝ) :
    kernelPart n K τ (IsChronologicalTuple n K) q =
      kernelPart n K τ (fun a => IsChronologicalTuple n K a ∧ HasNoUnitGap n K a) q +
        kernelPart n K τ (fun a => IsChronologicalTuple n K a ∧ ¬ HasNoUnitGap n K a) q := by
  unfold kernelPart
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  by_cases h1 : IsChronologicalTuple n K a <;> by_cases h2 : HasNoUnitGap n K a <;> simp [h1, h2]

end GreensCDRP.PolymerKernelLimit

end
