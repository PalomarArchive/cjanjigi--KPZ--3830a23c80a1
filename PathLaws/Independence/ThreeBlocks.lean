module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.Data.Fin.VecNotation

/-! Independence of three sigma-algebras from a two-stage factorization. -/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace PathLaws

/-- `b419`: independence of one block from the other two jointly gives three-block independence. -/
theorem three_indep {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (A B C : MeasurableSpace X)
    (hABC : Indep A (B ⊔ C) μ) (hBC : Indep B C μ) :
    iIndep ![A, B, C] μ := by
  classical
  -- The joined-block hypothesis gives both remaining pairwise factorizations.
  have hAB := indep_of_indep_of_le_right hABC le_sup_left
  have hAC := indep_of_indep_of_le_right hABC le_sup_right
  rw [Indep_iff] at hABC hBC hAB hAC
  rw [iIndep_iff]
  intro s f hf
  -- Factor a full three-event intersection through the joined later blocks.
  have ht (ha : MeasurableSet[A] (f 0)) (hb : MeasurableSet[B] (f 1))
      (hc : MeasurableSet[C] (f 2)) :
      μ (f 0 ∩ (f 1 ∩ f 2)) = μ (f 0) * (μ (f 1) * μ (f 2)) := by
    rw [hABC _ _ ha (((show B ≤ B ⊔ C from le_sup_left) _ hb).inter
      ((show C ≤ B ⊔ C from le_sup_right) _ hc)), hBC _ _ hb hc]
  -- Enumerate the eight finite selections of three blocks.
  fin_cases s
  · simp
  · change μ (⋂ i ∈ ({0} : Finset (Fin 3)), f i) = _
    simp
  · change μ (⋂ i ∈ ({1} : Finset (Fin 3)), f i) = _
    simp
  · simp at hf ⊢
    exact hAB _ _ hf.1 hf.2
  · change μ (⋂ i ∈ ({2} : Finset (Fin 3)), f i) = _
    simp
  · simp at hf ⊢
    exact hAC _ _ hf.1 hf.2
  · simp at hf ⊢
    exact hBC _ _ hf.1 hf.2
  · simp at hf ⊢
    exact ht hf.1 hf.2.1 hf.2.2

end PathLaws
