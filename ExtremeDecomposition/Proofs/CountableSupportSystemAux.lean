module

public import ExtremeDecomposition.Frozen.Limits.SupportSystem.IsBSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Sum
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology ENNReal

namespace ExtremeDecomposition

/-- Dynkin §4.2, countable branch: finite sums of singleton tests evaluate at
at most one point. -/
theorem sum_singleton_tests {Ω : Type*} (s : Finset Ω) [DecidableEq Ω] (c : Ω → ℝ) (ω : Ω) :
    (∑ x ∈ s, c x * ({x} : Set Ω).indicator (fun _ => (1 : ℝ)) ω) =
      if ω ∈ s then c ω else 0 := by
  classical
  simp [Set.indicator_apply]

/-- Dynkin §4.2.B, countable branch: the constant and singleton tests away
from one point generate every bounded measurable function by bounded limits. -/
theorem countable_support_closure {Ω : Type*} [m : MeasurableSpace Ω]
    [Countable Ω] (o : Ω) :
    HasSupportClosureProperty m
      ({fun _ : Ω => (1 : ℝ)} ∪
        (fun x : {x : Ω // x ≠ o} => ({x.val} : Set Ω).indicator (fun _ => (1 : ℝ))) ''
          Set.univ) := by
  classical
  intro H hW hadd hmul hlim f hf
  have hone : (fun _ : Ω => (1 : ℝ)) ∈ H := hW (Or.inl rfl)
  have hconst (c : ℝ) : (fun _ : Ω => c) ∈ H := by
    simpa only [mul_one] using hmul c _ hone
  have hsum (s : Finset Ω) (c : Ω → ℝ) (hs : o ∉ s) :
      (fun ω => ∑ x ∈ s, c x * ({x} : Set Ω).indicator (fun _ => (1 : ℝ)) ω) ∈ H := by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using hconst 0
    | @insert x s hx ih =>
      have hxo : x ≠ o := by
        intro h
        exact hs (h ▸ Finset.mem_insert_self x s)
      have hxH : ({x} : Set Ω).indicator (fun _ => (1 : ℝ)) ∈ H :=
        hW (Or.inr ⟨⟨x, hxo⟩, Set.mem_univ _, rfl⟩)
      have hsH := ih (fun ho => hs (Finset.mem_insert_of_mem ho))
      simpa only [Finset.sum_insert hx] using hadd _ (hmul (c x) _ hxH) _ hsH
  -- Enumerating the space gives finite sets eventually containing each nonbase point.
  have : Nonempty Ω := ⟨o⟩
  obtain ⟨e, he⟩ := exists_surjective_nat Ω
  let s (n : ℕ) : Finset Ω := ((Finset.range n).image e).erase o
  let p (n : ℕ) (ω : Ω) : ℝ :=
    f o + ∑ x ∈ s n, (f x - f o) * ({x} : Set Ω).indicator (fun _ => (1 : ℝ)) ω
  have hp (n : ℕ) (ω : Ω) : p n ω = if ω ∈ s n then f ω else f o := by
    dsimp only [p]
    rw [sum_singleton_tests]
    split_ifs <;> ring
  have hpH (n : ℕ) : p n ∈ H :=
    hadd _ (hconst (f o)) _ (hsum (s n) (fun x => f x - f o) (Finset.notMem_erase _ _))
  -- Each approximant is either the target value or its value at the base point.
  apply hlim p f hpH
  constructor
  · intro ω
    by_cases hω : ω = o
    · apply tendsto_congr' (Filter.Eventually.of_forall (fun n => ?_)) |>.2 tendsto_const_nhds
      rw [hp, hω, ite_eq_right (Finset.notMem_erase _ _)]
    · obtain ⟨k, hk⟩ := he ω
      apply tendsto_congr' (eventually_atTop.2 ⟨k + 1, fun n hn => ?_⟩) |>.2 tendsto_const_nhds
      rw [hp, ite_eq_left]
      exact Finset.mem_erase.mpr ⟨hω, Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (by omega), hk⟩⟩
  · obtain ⟨C, hC⟩ := hf.2
    refine ⟨C, fun n ω => ?_⟩
    rw [hp]
    split_ifs <;> exact hC _

end ExtremeDecomposition

end
