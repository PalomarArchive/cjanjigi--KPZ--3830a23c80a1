module

public import GreensCDRP.Chaos.Positivity.PolymerObjects
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import GreensCDRP.Chaos.Positivity.PolymerCells
import GreensCDRP.Chaos.Positivity.PolymerCollision
import RandomWalk.CollisionBound
import Mathlib.Tactic

/-!
# Run 093 intake: pos_L2

Discrete polymer kernels satisfy measurability, L² membership and uniform norm bounds.

Origin: Run 090 (drafting), audited in Run 093 (group IPDa)
-/

open MeasureTheory RandomWalk
open scoped BigOperators ENNReal

public section

namespace GreensCDRP

/-- Every polymer site is at a time at least one. -/
private theorem one_le_of_mem_polymerIndices {n : ℕ} {j : ℕ × ℤ} (hj : j ∈ polymerIndices n) :
    1 ≤ j.1 := by
  simp only [polymerIndices, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image] at hj
  obtain ⟨i, ⟨hi1, -⟩, z, -, rfl⟩ := hj
  exact hi1

/-- The product of the cell indicators is the indicator of the product cell. -/
private theorem prod_indicator_eq_indicator_pi (k : ℕ) (t : Fin k → Set (ℝ × ℝ))
    (q : Fin k → ℝ × ℝ) :
    ∏ j, (t j).indicator (fun _ => (1 : ℝ)) (q j) = (Set.univ.pi t).indicator 1 q := by
  rw [← Finset.coe_univ, Set.indicator_pi_one_apply]
  rfl

/-- For positive order the kernel is a finite sum of product-cell indicators. -/
private theorem polymerKernel_eq_sum (n k : ℕ) (τ : ℝ) (hk : k ≠ 0) :
    polymerKernel n k τ = fun q => ∑ a : Fin k → ↥(polymerIndices n),
      (if (∀ j, (a j).val.1 < polymerLength n) ∧ StrictMono (fun j => (a j).val.1) then
        walkVisitProbability (polymerLength n) k (fun j => (a j).val.1) (fun j => (a j).val.2) /
          (2 * Real.sqrt (polymerMesh n τ)) ^ k else 0) *
        (Set.univ.pi (fun j => polymerCell n τ (a j).val)).indicator 1 q := by
  classical
  unfold polymerKernel
  rw [ite_eq_right hk]
  funext q
  refine Finset.sum_congr rfl (fun a _ => ?_)
  split_ifs <;> simp only [prod_indicator_eq_indicator_pi, zero_mul]

theorem polymerKernel_properties :
    ∀ (n k : ℕ) (τ : ℝ), 0 < τ →
      Measurable (polymerKernel n k τ) ∧ MemLp (polymerKernel n k τ) 2 volume ∧
      (∀ᵐ q : Fin k → ℝ × ℝ ∂volume,
        ¬ ((∀ j, 0 < (q j).1 ∧ (q j).1 < τ) ∧ StrictMono (fun j => (q j).1)) →
          polymerKernel n k τ q = 0) ∧
      (k = 0 → polymerKernel n k τ = fun _ => 1) ∧
      (polymerLength n ≤ k → polymerKernel n k τ = 0) := by
  intro n k τ hτ
  classical
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hK : polymerKernel n 0 τ = fun _ => 1 := by
      unfold polymerKernel
      simp
    have hvol : (volume : Measure (Fin 0 → ℝ × ℝ)) Set.univ = 1 := by
      rw [← Set.pi_univ, volume_pi_pi]
      simp
    have : IsFiniteMeasure (volume : Measure (Fin 0 → ℝ × ℝ)) :=
      ⟨by rw [hvol]; exact ENNReal.one_lt_top⟩
    refine ⟨by rw [hK]; exact measurable_const, by rw [hK]; exact memLp_const 1, ?_,
      fun _ => hK, fun h => ?_⟩
    · exact Filter.Eventually.of_forall
        (fun q hq => absurd ⟨fun j => j.elim0, fun j => j.elim0⟩ hq)
    · exfalso
      unfold polymerLength at h
      omega
  · have hε : 0 < polymerMesh n τ := by
      unfold polymerMesh polymerLength
      positivity
    set d : (Fin k → ↥(polymerIndices n)) → ℝ := fun a =>
      if (∀ j, (a j).val.1 < polymerLength n) ∧ StrictMono (fun j => (a j).val.1) then
        walkVisitProbability (polymerLength n) k (fun j => (a j).val.1)
          (fun j => (a j).val.2) / (2 * Real.sqrt (polymerMesh n τ)) ^ k
      else 0 with hd
    set S : (Fin k → ↥(polymerIndices n)) → Set (Fin k → ℝ × ℝ) := fun a =>
      Set.univ.pi (fun j => polymerCell n τ (a j).val) with hSdef
    have hSm : ∀ a, MeasurableSet (S a) := fun a =>
      MeasurableSet.univ_pi (fun j => measurableSet_polymerCell n τ _)
    have hSf : ∀ a, volume (S a) ≠ ∞ := fun a => by
      simp only [hSdef]
      rw [volume_pi_pi]
      exact ENNReal.prod_ne_top (fun j _ => volume_polymerCell_ne_top n τ _)
    have hK : polymerKernel n k τ = fun q => ∑ a, d a * (S a).indicator 1 q :=
      polymerKernel_eq_sum n k τ hk.ne'
    -- Neither guard can hold once the order reaches `N`.
    have hguard : ∀ a : Fin k → ↥(polymerIndices n),
        ((∀ j, (a j).val.1 < polymerLength n) ∧ StrictMono (fun j => (a j).val.1)) →
          k ≤ polymerLength n - 1 := by
      rintro a ⟨hlt, hmono⟩
      have hsub : Finset.univ.image (fun j => (a j).val.1) ⊆
          Finset.Icc 1 (polymerLength n - 1) := by
        intro i hi
        simp only [Finset.mem_image, Finset.mem_univ, true_and] at hi
        obtain ⟨j, rfl⟩ := hi
        have h1 := one_le_of_mem_polymerIndices (a j).property
        have h2 := hlt j
        simp only [Finset.mem_Icc]
        omega
      have hc := Finset.card_le_card hsub
      rwa [Finset.card_image_of_injective _ hmono.injective, Finset.card_univ,
        Fintype.card_fin, Nat.card_Icc, Nat.add_sub_cancel] at hc
    refine ⟨?_, ?_, ?_, fun h => absurd h hk.ne', fun hNk => ?_⟩
    · rw [hK]
      exact Finset.measurable_sum _ (fun a _ =>
        (measurable_one.indicator (hSm a)).const_mul (d a))
    · rw [hK]
      refine memLp_finsetSum Finset.univ (fun a _ => ?_)
      exact (memLp_indicator_const 2 (hSm a) (1 : ℝ) (Or.inr (hSf a))).const_mul (d a)
    · -- A.e. chronological support: off the null set where some time is exactly `0`.
      have hnull : ∀ j : Fin k,
          (volume : Measure (Fin k → ℝ × ℝ)) {q | (q j).1 = 0} = 0 := by
        intro j
        have hset : {q : Fin k → ℝ × ℝ | (q j).1 = 0} =
            Function.eval j ⁻¹' ({0} ×ˢ Set.univ) := by
          ext q
          simp
        rw [hset, volume_pi]
        apply Measure.pi_eval_preimage_null
        rw [Measure.volume_eq_prod, Measure.prod_prod]
        simp
      have hae : ∀ᵐ q : Fin k → ℝ × ℝ ∂volume, ∀ j, (q j).1 ≠ 0 := by
        rw [ae_all_iff]
        intro j
        exact measure_mono_null (fun q hq => by simpa using hq) (hnull j)
      filter_upwards [hae] with q hq hnot
      by_contra hK0
      apply hnot
      rw [hK] at hK0
      obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero hK0
      have hda : d a ≠ 0 := left_ne_zero_of_mul ha
      have hqS : q ∈ S a := by
        by_contra hq'
        simp [hq'] at ha
      have hG : (∀ j, (a j).val.1 < polymerLength n) ∧ StrictMono (fun j => (a j).val.1) := by
        by_contra hG
        simp [hd, hG] at hda
      have hcell : ∀ j, q j ∈ polymerCell n τ (a j).val := fun j => hqS j (Set.mem_univ j)
      simp only [polymerCell, Set.mem_prod, Set.mem_Ico] at hcell
      have hτN : (polymerLength n : ℝ) * polymerMesh n τ = τ := by
        unfold polymerMesh polymerLength
        field_simp
      refine ⟨fun j => ⟨?_, ?_⟩, ?_⟩
      · have h1 : (1 : ℝ) ≤ (a j).val.1 := by
          exact_mod_cast one_le_of_mem_polymerIndices (a j).property
        have h0 : 0 ≤ (q j).1 := le_trans (by nlinarith) (hcell j).1.1
        exact lt_of_le_of_ne h0 (Ne.symm (hq j))
      · have hlt : ((a j).val.1 : ℝ) + 1 ≤ polymerLength n := by exact_mod_cast hG.1 j
        calc (q j).1 < (a j).val.1 * polymerMesh n τ := (hcell j).1.2
          _ < polymerLength n * polymerMesh n τ := by nlinarith
          _ = τ := hτN
      · intro j j' hjj'
        have hi : (a j).val.1 + 1 ≤ (a j').val.1 := hG.2 hjj'
        have hi' : ((a j).val.1 : ℝ) + 1 ≤ (a j').val.1 := by exact_mod_cast hi
        calc (q j).1 < (a j).val.1 * polymerMesh n τ := (hcell j).1.2
          _ ≤ ((a j').val.1 - 1) * polymerMesh n τ := by nlinarith
          _ ≤ (q j').1 := (hcell j').1.1
    · rw [hK]
      funext q
      simp only [Pi.zero_apply]
      refine Finset.sum_eq_zero (fun a _ => ?_)
      have hG : ¬ ((∀ j, (a j).val.1 < polymerLength n) ∧
          StrictMono (fun j => (a j).val.1)) := fun h => by
        have := hguard a h
        have hN : 2 ≤ polymerLength n := by unfold polymerLength; omega
        omega
      simp [hd, hG]

/-- One absolute constant, selected before the mesh, order and duration. -/
theorem polymerKernel_norm_bound :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (n k : ℕ) (τ : ℝ), 0 < τ →
      (eLpNorm (polymerKernel n k τ) 2 volume).toReal ^ 2 ≤
        C ^ (k + 1) * τ ^ ((k : ℝ) / 2) *
          Real.Gamma (1 / 2) ^ (k + 1) / Real.Gamma (((k : ℝ) + 1) / 2) := by
  obtain ⟨C, hC, hbound⟩ := RandomWalk.expect_choose_collision_le
  refine ⟨C, hC, fun n k τ hτ => ?_⟩
  have hε : 0 < polymerMesh n τ := by
    unfold polymerMesh polymerLength
    positivity
  have hN : (0 : ℝ) < polymerLength n := by
    unfold polymerLength
    positivity
  have hX := hbound (polymerLength n) k
  rw [polymerKernel_norm_eq_overlap n k τ hτ]
  unfold polymerInteriorOverlap
  have hΓ : 0 ≤ Real.Gamma (1 / 2) ^ (k + 1) / Real.Gamma (((k : ℝ) + 1) / 2) :=
    div_nonneg (pow_nonneg (Real.Gamma_pos_of_pos (by norm_num)).le _)
      (Real.Gamma_pos_of_pos (by positivity)).le
  have hfac : (Real.sqrt (polymerMesh n τ) / 2) ^ k * (polymerLength n : ℝ) ^ ((k : ℝ) / 2) ≤
      τ ^ ((k : ℝ) / 2) := by
    have h1 : Real.sqrt (polymerMesh n τ) ^ k * (polymerLength n : ℝ) ^ ((k : ℝ) / 2) =
        τ ^ ((k : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hε.le,
        show (1 / 2 : ℝ) * (k : ℝ) = (k : ℝ) / 2 by ring, ← Real.mul_rpow hε.le hN.le]
      congr 1
      unfold polymerMesh
      field_simp
    rw [div_pow, div_mul_eq_mul_div, h1]
    exact div_le_self (by positivity) (one_le_pow₀ (by norm_num))
  calc (Real.sqrt (polymerMesh n τ) / 2) ^ k *
        (𝔼 e ∈ walkBridges (polymerLength n), 𝔼 f ∈ walkBridges (polymerLength n),
          (Nat.choose ((Finset.Icc 1 (polymerLength n - 1)).filter
            (fun i => walkPosition e i = walkPosition f i)).card k : ℝ))
      ≤ (Real.sqrt (polymerMesh n τ) / 2) ^ k *
          (C ^ (k + 1) * (polymerLength n : ℝ) ^ ((k : ℝ) / 2) *
            Real.Gamma (1 / 2) ^ (k + 1) / Real.Gamma (((k : ℝ) + 1) / 2)) :=
        mul_le_mul_of_nonneg_left hX (by positivity)
    _ = C ^ (k + 1) * ((Real.sqrt (polymerMesh n τ) / 2) ^ k *
          (polymerLength n : ℝ) ^ ((k : ℝ) / 2)) *
          (Real.Gamma (1 / 2) ^ (k + 1) / Real.Gamma (((k : ℝ) + 1) / 2)) := by ring
    _ ≤ C ^ (k + 1) * τ ^ ((k : ℝ) / 2) *
          (Real.Gamma (1 / 2) ^ (k + 1) / Real.Gamma (((k : ℝ) + 1) / 2)) := by
        gcongr
    _ = C ^ (k + 1) * τ ^ ((k : ℝ) / 2) *
          Real.Gamma (1 / 2) ^ (k + 1) / Real.Gamma (((k : ℝ) + 1) / 2) := by ring

end GreensCDRP

end
