module

public import GreensCDRP.Continuity.KCSets
public import Mathlib.Data.Nat.Dist
import Mathlib.Tactic

/-!
# Grid steps that preserve the ordered domain

The grid path used for `thm:KC` must preserve the gap between its last two coordinates.
First raise the last coordinate if needed, then move cube coordinates and the penultimate
coordinate, and only then lower the last coordinate. This supplies the domain-preserving
steps in the corrected parent-chain construction for `kolm-c-11`.
-/

@[expose] public section

namespace GreensCDRP

private theorem update_mem {m : ℕ} {δ : ℝ} {l k : Fin (m + 2) → ℕ}
    (hk : kcPt m l k ∈ kolmogorovChentsovIndexSet m δ) (i : Fin (m + 2)) (n : ℕ)
    (hn : (n : ℝ) / 2 ^ l i ∈ Set.Icc (0 : ℝ) 1)
    (hp : i = Fin.castSucc (Fin.last m) →
      (n : ℝ) / 2 ^ l i + δ ≤ kcPt m l k (Fin.last (m + 1)))
    (ht : i = Fin.last (m + 1) →
      kcPt m l k (Fin.castSucc (Fin.last m)) + δ ≤ (n : ℝ) / 2 ^ l i) :
    kcPt m l (Function.update k i n) ∈ kolmogorovChentsovIndexSet m δ := by
  simp only [kolmogorovChentsovIndexSet, Set.mem_ofPred_eq, kcPt_apply] at hk ⊢
  have hδ : 0 ≤ δ := by linarith [hk.2.2.1]
  refine ⟨fun j => ?_, ?_, ?_, ?_, ?_⟩
  · by_cases h : Fin.castAdd 2 j = i
    · simpa only [h, Function.update_self] using hn
    · simpa only [Function.update_of_ne h] using hk.1 j
  · by_cases h : Fin.castSucc (Fin.last m) = i
    · simpa only [h, Function.update_self] using hn.1
    · simpa only [Function.update_of_ne h] using hk.2.1
  · linarith
  · by_cases h : i = Fin.castSucc (Fin.last m)
    · subst i
      simpa only [kcPt_apply, Function.update_self,
        Function.update_of_ne (castSucc_last_ne_last m).symm] using hp rfl
    · by_cases h' : i = Fin.last (m + 1)
      · subst i
        simpa only [kcPt_apply, Function.update_self,
          Function.update_of_ne (castSucc_last_ne_last m)] using ht rfl
      · simpa only [Function.update_of_ne (Ne.symm h),
          Function.update_of_ne (Ne.symm h')] using hk.2.2.2.1
  · by_cases h : Fin.last (m + 1) = i
    · simpa only [h, Function.update_self] using hn.2
    · simpa only [Function.update_of_ne h] using hk.2.2.2.2

private theorem step_result {m : ℕ} {δ : ℝ} {l k k' : Fin (m + 2) → ℕ}
    (i : Fin (m + 2)) (n : ℕ)
    (ha : (n = k i + 1 ∧ k i < k' i) ∨ (k i = n + 1 ∧ k' i < k i))
    (hm : kcPt m l (Function.update k i n) ∈ kolmogorovChentsovIndexSet m δ) :
    ∃ (i : Fin (m + 2)) (k'' : Fin (m + 2) → ℕ),
      (k'' = Function.update k i (k i + 1) ∨ k = Function.update k'' i (k'' i + 1)) ∧
      kcPt m l k'' ∈ kolmogorovChentsovIndexSet m δ ∧
      ∀ j, Nat.dist (k'' j) (k' j) + (if j = i then 1 else 0) = Nat.dist (k j) (k' j) := by
  classical
  refine ⟨i, Function.update k i n, ?_, hm, ?_⟩
  · rcases ha with ⟨h, _⟩ | ⟨h, _⟩
    · exact Or.inl (by rw [h])
    · right
      funext j
      by_cases hj : j = i
      · subst j
        simpa only [Function.update_self] using h
      · simp only [Function.update_of_ne hj]
  · intro j
    by_cases hj : j = i
    · subst j
      simp only [Function.update_self, ↓reduceIte, Nat.dist]
      rcases ha with ⟨h, ht⟩ | ⟨h, ht⟩ <;> omega
    · simp only [Function.update_of_ne hj, hj, ↓reduceIte, Nat.add_zero]

/-- Take one axis step toward the target grid point while preserving `kolmogorovChentsovIndexSet` and reducing
the total coordinate distance by one (`thm:KC`, grid path for `kolm-c-11`). -/
theorem kc_grid_step {m : ℕ} {δ : ℝ} (l : Fin (m + 2) → ℕ) {k k' : Fin (m + 2) → ℕ}
    (hk : kcPt m l k ∈ kolmogorovChentsovIndexSet m δ) (hk' : kcPt m l k' ∈ kolmogorovChentsovIndexSet m δ) (hne : k ≠ k') :
    ∃ (i : Fin (m + 2)) (k'' : Fin (m + 2) → ℕ),
      (k'' = Function.update k i (k i + 1) ∨ k = Function.update k'' i (k'' i + 1)) ∧
      kcPt m l k'' ∈ kolmogorovChentsovIndexSet m δ ∧
      ∀ j, Nat.dist (k'' j) (k' j) + (if j = i then 1 else 0) = Nat.dist (k j) (k' j) := by
  classical
  -- Every proposed step stays between the two endpoint values in its coordinate.
  have hbounds (i : Fin (m + 2)) (n : ℕ)
      (hhi : n ≤ max (k i) (k' i)) :
      (n : ℝ) / 2 ^ l i ∈ Set.Icc (0 : ℝ) 1 := by
    have hi := mem_Icc_of_mem_kcIndexSet hk i
    have hi' := mem_Icc_of_mem_kcIndexSet hk' i
    have hupper : n ≤ k i ∨ n ≤ k' i := by omega
    refine ⟨by positivity, ?_⟩
    rcases hupper with h | h
    · exact (div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)).trans hi.2
    · exact (div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)).trans hi'.2
  have hup (i : Fin (m + 2)) (h : k i < k' i) :
      (k i : ℝ) / 2 ^ l i ≤ ((k i + 1 : ℕ) : ℝ) / 2 ^ l i ∧
      ((k i + 1 : ℕ) : ℝ) / 2 ^ l i ≤ (k' i : ℝ) / 2 ^ l i := by
    constructor
    · apply div_le_div_of_nonneg_right _ (by positivity)
      exact_mod_cast (show k i ≤ k i + 1 by omega)
    · apply div_le_div_of_nonneg_right _ (by positivity)
      exact_mod_cast (show k i + 1 ≤ k' i by omega)
  have hdown (i : Fin (m + 2)) (h : k' i < k i) :
      (k' i : ℝ) / 2 ^ l i ≤ ((k i - 1 : ℕ) : ℝ) / 2 ^ l i ∧
      ((k i - 1 : ℕ) : ℝ) / 2 ^ l i ≤ (k i : ℝ) / 2 ^ l i := by
    constructor
    · apply div_le_div_of_nonneg_right _ (by positivity)
      exact_mod_cast (show k' i ≤ k i - 1 by omega)
    · apply div_le_div_of_nonneg_right _ (by positivity)
      exact_mod_cast (show k i - 1 ≤ k i by omega)
  have hk0 := hk
  have hk1 := hk'
  simp only [kolmogorovChentsovIndexSet, Set.mem_ofPred_eq, kcPt_apply] at hk0 hk1
  -- Raising the last coordinate can only enlarge the available gap.
  by_cases ht : k (Fin.last (m + 1)) < k' (Fin.last (m + 1))
  · apply step_result (Fin.last (m + 1)) (k (Fin.last (m + 1)) + 1) (Or.inl ⟨rfl, ht⟩)
    apply update_mem hk _ _ (hbounds _ _ (by omega))
    · intro h
      exact False.elim ((castSucc_last_ne_last m) h.symm)
    · intro _
      exact hk0.2.2.2.1.trans (hup _ ht).1
  · have ht' : k' (Fin.last (m + 1)) ≤ k (Fin.last (m + 1)) := by omega
    have hlast : (k' (Fin.last (m + 1)) : ℝ) / 2 ^ l (Fin.last (m + 1)) ≤
        (k (Fin.last (m + 1)) : ℝ) / 2 ^ l (Fin.last (m + 1)) :=
      div_le_div_of_nonneg_right (by exact_mod_cast ht') (by positivity)
    -- Cube coordinates do not affect the ordered pair.
    by_cases hc : ∃ j : Fin m, k (Fin.castAdd 2 j) ≠ k' (Fin.castAdd 2 j)
    · obtain ⟨j, hj⟩ := hc
      by_cases h : k (Fin.castAdd 2 j) < k' (Fin.castAdd 2 j)
      · apply step_result (Fin.castAdd 2 j) (k (Fin.castAdd 2 j) + 1) (Or.inl ⟨rfl, h⟩)
        apply update_mem hk _ _ (hbounds _ _ (by omega))
        · intro he; exact False.elim (castAdd_ne_castSucc_last j he)
        · intro he; exact False.elim (castAdd_ne_last j he)
      · have hd : k' (Fin.castAdd 2 j) < k (Fin.castAdd 2 j) := by omega
        apply step_result (Fin.castAdd 2 j) (k (Fin.castAdd 2 j) - 1) (Or.inr ⟨by omega, hd⟩)
        apply update_mem hk _ _ (hbounds _ _ (by omega))
        · intro he; exact False.elim (castAdd_ne_castSucc_last j he)
        · intro he; exact False.elim (castAdd_ne_last j he)
    · -- With cube coordinates settled, move the penultimate coordinate toward its target.
      by_cases hp : k' (Fin.castSucc (Fin.last m)) < k (Fin.castSucc (Fin.last m))
      · apply step_result (Fin.castSucc (Fin.last m)) (k (Fin.castSucc (Fin.last m)) - 1)
          (Or.inr ⟨by omega, hp⟩)
        apply update_mem hk _ _ (hbounds _ _ (by omega))
        · intro _
          exact add_le_add (hdown _ hp).2 (le_refl δ) |>.trans hk0.2.2.2.1
        · intro he; exact False.elim (castSucc_last_ne_last m he)
      · by_cases hp' : k (Fin.castSucc (Fin.last m)) < k' (Fin.castSucc (Fin.last m))
        · apply step_result (Fin.castSucc (Fin.last m)) (k (Fin.castSucc (Fin.last m)) + 1)
            (Or.inl ⟨rfl, hp'⟩)
          apply update_mem hk _ _ (hbounds _ _ (by omega))
          · intro _
            exact (add_le_add (hup _ hp').2 (le_refl δ)).trans (hk1.2.2.2.1.trans hlast)
          · intro he; exact False.elim (castSucc_last_ne_last m he)
        · -- Only the last coordinate remains; the target gap permits the downward step.
          have hpeq : k (Fin.castSucc (Fin.last m)) = k' (Fin.castSucc (Fin.last m)) := by omega
          have hd : k' (Fin.last (m + 1)) < k (Fin.last (m + 1)) := by
            by_contra h
            have heq : k = k' := by
              funext i
              rcases fin_cases_kc i with ⟨j, rfl⟩ | rfl | rfl
              · by_contra hj
                exact hc ⟨j, hj⟩
              · exact hpeq
              · omega
            exact hne heq
          apply step_result (Fin.last (m + 1)) (k (Fin.last (m + 1)) - 1)
            (Or.inr ⟨by omega, hd⟩)
          apply update_mem hk _ _ (hbounds _ _ (by omega))
          · intro he; exact False.elim ((castSucc_last_ne_last m) he.symm)
          · intro _
            rw [kcPt_apply, hpeq]
            exact hk1.2.2.2.1.trans (hdown _ hd).1

end GreensCDRP

end
