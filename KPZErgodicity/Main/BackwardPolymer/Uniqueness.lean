module

public import KPZErgodicity.Frozen.Main.BackwardPolymer.IsBackwardPolymer
public import PathLaws.Measure.FiniteEvaluationExt
public import Mathlib.Data.Finset.Sort
public import Mathlib.Topology.Order.DenselyOrdered

@[expose] public section

open MeasureTheory

namespace KPZErgodicity

/-- The finite mesh characterization determines a backward polymer law (pi, lm:sem-pol(a)). -/
theorem backwardPolymer_unique (z : GreensCDRP.NormalizedGreenFunction)
    (b : SignedCocycle) (lam : ℝ) (sig : BusemannSign) (t y : ℝ)
    (Q R : BackwardPolymerLaw t)
    (hQ : is_backward_polymer z b lam sig t y Q)
    (hR : is_backward_polymer z b lam sig t y R) : Q = R := by
  classical
  apply ProbabilityMeasure.toMeasure_injective
  let D : Set (Set.Iic t) := {s | s.1 < t}
  have hD : Dense D := by
    intro x
    rw [closure_subtype]
    have heq : ((↑) : Set.Iic t → ℝ) '' D = Set.Iio t := by
      ext a
      constructor
      · rintro ⟨s, hs, rfl⟩
        exact hs
      · intro ha
        exact ⟨⟨a, le_of_lt ha⟩, ha, rfl⟩
    rw [heq, closure_Iio]
    exact x.2
  let : LocallyCompactSpace (Set.Iic t) := isClosed_Iic.locallyCompactSpace
  -- Strictly earlier evaluations determine continuous paths, including at the endpoint.
  apply PathLaws.eq_of_finset_eval_map_eq_on_dense Q.toMeasure R.toMeasure D hD
  intro F
  -- Sort the finite evaluations and append the endpoint to form a strict mesh.
  let e := F.orderIsoOfFin rfl
  let τ : Fin (F.card + 1) → Set.Iic t := Fin.snoc (fun i => (e i).1.1) ⟨t, le_rfl⟩
  have hτ : StrictMono τ := by
    intro i j
    refine Fin.lastCases ?_ (fun j => ?_) j
    · refine Fin.lastCases ?_ (fun i => ?_) i
      · intro hij; exact (lt_irrefl _ hij).elim
      · intro hij
        simp only [τ, Fin.snoc_castSucc, Fin.snoc_last]
        change (e i).1.1.1 < t
        exact (e i).1.2
    · refine Fin.lastCases ?_ (fun i => ?_) i
      · intro hij
        have := Fin.le_last j.castSucc
        omega
      · intro hij
        simpa [τ] using e.strictMono (Fin.castSucc_lt_castSucc_iff.mp hij)
  have hlast : (τ (Fin.last F.card)).1 = t := by simp [τ]
  -- Compare the two finite mesh laws using their shared characterization.
  have hm := (hQ.2 F.card τ hτ hlast).trans (hR.2 F.card τ hτ hlast).symm
  -- Measurably reindex the mesh evaluations by the original finite set.
  let p : (Fin F.card → ℝ) → (F → ℝ) := fun u x => u (e.symm x)
  have hp : Measurable p := Measurable.of_eval fun x => measurable_pi_apply (e.symm x)
  have heval : Measurable (fun X : BackwardPolymerPath t => fun i : Fin F.card => X (τ i.castSucc)) :=
    Measurable.of_eval fun i => ContinuousMap.measurable_eval _
  have hmap := congrArg (Measure.map p) hm
  rw [Measure.map_map hp heval, Measure.map_map hp heval] at hmap
  simpa only [Function.comp_def, p, τ, Fin.snoc_castSucc, OrderIso.apply_symm_apply] using hmap

end KPZErgodicity
