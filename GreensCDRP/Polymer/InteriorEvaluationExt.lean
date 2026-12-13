module

public import GreensCDRP.Frozen.Polymer.IsP2PPolymer
public import PathLaws.Measure.FiniteEvaluationExt
public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.Fin.Tuple
public import Mathlib.Topology.Order.DenselyOrdered

@[expose] public section

namespace GreensCDRP

open MeasureTheory Set

/-- The interior marginals determine the continuous polymer law, as in
`prop:polyexist(i)` and `eq:p2pdef`. -/
theorem eq_of_isP2PPolymer_provider
    (z : NormalizedGreenFunction) (β s y t x : ℝ) (h : s < t) (Q R : PathLaw s t)
    (hQ : IsP2PPolymer z β s y t x h Q)
    (hR : IsP2PPolymer z β s y t x h R) : Q = R := by
  classical
  let D : Set ↥(Icc s t) := {u | s < u.1 ∧ u.1 < t}
  -- The open interval is dense in the closed interval.
  have hD : Dense D := by
    intro u
    rw [closure_subtype]
    have himage : Subtype.val '' D = Ioo s t := by
      ext a
      constructor
      · rintro ⟨v, hv, rfl⟩
        exact hv
      · intro ha
        exact ⟨⟨a, ha.1.le, ha.2.le⟩, ha, rfl⟩
    rw [himage, closure_Ioo h.ne]
    exact u.2
  apply ProbabilityMeasure.toMeasure_injective
  apply PathLaws.eq_of_finset_eval_map_eq_on_dense Q.toMeasure R.toMeasure D hD
  intro F
  -- Sort the interior observations and pad the sorted tuple with both endpoints.
  let e := F.orderIsoOfFin rfl
  let u : Fin F.card → ↥(Icc s t) := fun i => (e i).1.1
  let l : ↥(Icc s t) := ⟨s, le_rfl, h.le⟩
  let r : ↥(Icc s t) := ⟨t, h.le, le_rfl⟩
  let τ : Fin (F.card + 2) → ↥(Icc s t) := Fin.cons l (Fin.snoc u r)
  have hu : StrictMono u := fun i j hij => e.strictMono hij
  have hτ : StrictMono τ := by
    apply Fin.strictMono_cons.mpr
    constructor
    · intro j
      refine Fin.lastCases ?_ (fun i => ?_) j
      · simpa only [Fin.snoc_last] using (Subtype.coe_lt_coe.mp h : l < r)
      · simpa only [Fin.snoc_castSucc] using (Subtype.coe_lt_coe.mp (e i).1.2.1 : l < u i)
    · intro i j
      refine Fin.lastCases ?_ (fun b => ?_) j
      · refine Fin.lastCases ?_ (fun a => ?_) i
        · intro hij
          exact False.elim (lt_irrefl _ hij)
        · intro _
          simpa only [Fin.snoc_castSucc, Fin.snoc_last] using (Subtype.coe_lt_coe.mp (e a).1.2.2 : u a < r)
      · refine Fin.lastCases ?_ (fun a => ?_) i
        · intro hij
          exact False.elim (not_lt_of_ge (Fin.le_last _) hij)
        · intro hij
          simpa only [Fin.snoc_castSucc] using hu (Fin.castSucc_lt_castSucc_iff.mp hij)
  have hleft : (τ 0).1 = s := rfl
  have hright : (τ (Fin.last (F.card + 1))).1 = t := by simp [τ, r]
  -- The characterizations give the same sorted marginal; guards are proof irrelevant.
  obtain ⟨hdenQ, hstepQ, heQ⟩ := hQ F.card τ hτ hleft hright
  obtain ⟨hdenR, hstepR, heR⟩ := hR F.card τ hτ hleft hright
  have heq : Q.toMeasure.map (fun X => fun i : Fin F.card => X (u i)) =
      R.toMeasure.map (fun X => fun i : Fin F.card => X (u i)) := by
    simpa only [τ, ← Fin.succ_castSucc, Fin.cons_succ, Fin.snoc_castSucc] using heQ.trans heR.symm
  -- Undo the sorting by the inverse order isomorphism.
  let v : (Fin F.card → ℝ) → (F → ℝ) := fun w a => w (e.symm a)
  have hv : Measurable v := Measurable.of_eval fun a => measurable_pi_apply _
  have hm : Measurable (fun X : Path s t => fun i : Fin F.card => X (u i)) :=
    Measurable.of_eval fun i => ContinuousMap.measurable_eval _
  have hmapped := congrArg (Measure.map v) heq
  rw [Measure.map_map hv hm, Measure.map_map hv hm] at hmapped
  simpa only [v, u, Function.comp_def, OrderIso.apply_symm_apply] using hmapped

end GreensCDRP
