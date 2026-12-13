module

public import ExtremeDecomposition.Provider.Markov.MarkovProcess.ExistsUniqueFutureLaw
public import ExtremeDecomposition.Proofs.MarkovCylinderCheckArbitraryAux
public import ExtremeDecomposition.Frozen.Markov.MarkovProcess.IsSplicingKernel

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology ProbabilityTheory

namespace ExtremeDecomposition

variable {S : Type*} [LinearOrder S] {E : S → Type*}
  [∀ t, MeasurableSpace (E t)]

/-- Dynkin (9.3): fixing the old path makes splicing a measurable map. -/
theorem measurable_spliceFuture (r : S) (ω : ProcessPath E) :
    Measurable (spliceFuture r ω) := by
  apply Measurable.of_eval
  intro t
  by_cases h : r < t
  · simpa only [spliceFuture, dite_eq_left h] using
      (measurable_pi_apply (⟨t, h⟩ : Ioi r))
  · simpa only [spliceFuture, dite_eq_right h] using
      (measurable_const : Measurable (fun _ : FuturePath E r => ω t))

/-- Dynkin (9.2): the first future coordinate has the transition marginal,
followed by the same chronological transitions. -/
private theorem future_law_ordered_rectangle (p : TransitionKernels E) (r : S) (x : E r)
    (Q : ProbabilityMeasure (FuturePath E r)) (hQ : IsFutureLaw p r x Q)
    (t : Ioi r) (ts : List (Ioi r)) (ht : (t :: ts).IsChain (· < ·))
    (A : ∀ u : Ioi r, Set (E u.val)) (hA : ∀ u, MeasurableSet (A u)) :
    (Q : Measure (FuturePath E r)) {y | ∀ u ∈ t :: ts, y u ∈ A u} =
      ∫⁻ z, cylinderKernel (fun (u v : Ioi r) h => p u.val v.val h)
        A hA t ts ht z univ ∂((p r t.val t.property x).restrict (A t)) := by
  classical
  let B (u : S) : Set (E u) := if h : r < u then A ⟨u, h⟩ else univ
  have hB (u : S) : MeasurableSet (B u) := by
    dsimp only [B]
    split
    · exact hA _
    · exact MeasurableSet.univ
  have hBu (u : Ioi r) : B u.val = A u := dite_eq_left u.property
  have hchain : (r :: (t :: ts).map Subtype.val).IsChain (· < ·) := by
    apply ((List.isChain_map Subtype.val).2 ht).cons
    intro u hu
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp (List.mem_of_mem_head? hu)
    exact v.property
  have he := hQ ((t :: ts).map Subtype.val) hchain B hB
  simp only [List.mem_map_of_injective Subtype.val_injective, hBu] at he
  rw [he]
  change (cylinderKernel p B hB t.val (ts.map Subtype.val) _ ∘ₖ
    (p r t.val t.property).restrict (hB t.val)) x univ = _
  rw [Kernel.comp_apply' _ _ _ MeasurableSet.univ, Kernel.restrict_apply]
  have hk := cylinderKernel_future p r B hB t ts ht
  simp only [hBu] at hk
  rw [← hk, hBu]

/-- Dynkin (9.2): a future law satisfies the ordered entrance-law formula
on its own time set. -/
private theorem future_law_ordered_formula (p : TransitionKernels E) (r : S) (x : E r)
    (Q : ProbabilityMeasure (FuturePath E r)) (hQ : IsFutureLaw p r x Q) :
    ∀ (t : Ioi r) (ts : List (Ioi r)) (ht : (t :: ts).IsChain (· < ·))
      (A : ∀ u : Ioi r, Set (E u.val)) (hA : ∀ u, MeasurableSet (A u)),
      (Q : Measure (FuturePath E r)) {y | ∀ u ∈ t :: ts, y u ∈ A u} =
        ∫⁻ z, cylinderKernel (fun (u v : Ioi r) h => p u.val v.val h)
          A hA t ts ht z univ
          ∂((Q.map (processCoordinate t) : Measure (E t.val)).restrict (A t)) := by
  classical
  -- The one-coordinate rectangle identifies the entrance marginal.
  have hmarg (t : Ioi r) :
      (Q.map (processCoordinate t) : Measure (E t.val)) = p r t.val t.property x := by
    ext B hB
    let A : ∀ u : Ioi r, Set (E u.val) := Function.update (fun _ => univ) t B
    have hA : ∀ u, MeasurableSet (A u) := by
      intro u
      by_cases he : u = t
      · subst u; simpa only [A, Function.update_self] using hB
      · simpa only [A, Function.update_of_ne he] using MeasurableSet.univ
    have he := future_law_ordered_rectangle p r x Q hQ t [] (by simp) A hA
    have hcoord : Measurable (processCoordinate (E := fun u : Ioi r => E u.val) t) :=
      measurable_pi_apply t
    rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply hcoord hB]
    change (Q : Measure (FuturePath E r)) {y | y t ∈ B} = _
    simpa only [List.forall_mem_singleton, A, Function.update_self, cylinderKernel,
      measure_univ, lintegral_one, Measure.restrict_apply_univ] using he
  intro t ts ht A hA
  rw [hmarg]
  exact future_law_ordered_rectangle p r x Q hQ t ts ht A hA

/-- Dynkin (9.2)–(9.3), 5.1.B: an ordered rectangle in a splicing row factors
at a later cut. The cut may carry the universal event. -/
theorem splicing_ordered_cylinder_cut_integral (p : TransitionKernels E) (r : S)
    (pi : MarkovKernel (ProcessPath E)) (hpi : IsSplicingKernel p r pi)
    (ω : ProcessPath E) (s : Ioi r) (us vs : List (Ioi r))
    (hu : (us ++ [s]).IsChain (· < ·)) (hv : (s :: vs).IsChain (· < ·))
    (huv : (us ++ s :: vs).IsChain (· < ·))
    (A : ∀ t, Set (E t)) (hA : ∀ t, MeasurableSet (A t)) :
    pi.val ω {η | ∀ t ∈ us ++ s :: vs, η t.val ∈ A t.val} =
      ∫⁻ η in {η : ProcessPath E | ∀ t ∈ us ++ [s], η t.val ∈ A t.val},
        cylinderKernel p A hA s.val (vs.map Subtype.val)
          ((List.isChain_map Subtype.val).2 hv) (η s.val) univ ∂pi.val ω := by
  obtain ⟨Q, hQ, hrow⟩ := hpi ω
  have hmeas := measurable_spliceFuture r ω
  have hf : Measurable (fun η : ProcessPath E =>
      cylinderKernel p A hA s.val (vs.map Subtype.val)
        ((List.isChain_map Subtype.val).2 hv) (η s.val) univ) :=
    ((cylinderKernel p A hA s.val (vs.map Subtype.val)
      ((List.isChain_map Subtype.val).2 hv)).measurable_coe MeasurableSet.univ).comp
        (measurable_pi_apply s.val)
  have hC : MeasurableSet
      {η : ProcessPath E | ∀ t ∈ us ++ [s], η t.val ∈ A t.val} := by
    convert MeasurableSet.biInter (us ++ [s]).finite_toSet.countable (fun t _ =>
      (hA t.val).preimage (measurable_pi_apply t.val)) using 1
    ext η
    simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_ofPred_eq]
  have hD : MeasurableSet
      {η : ProcessPath E | ∀ t ∈ us ++ s :: vs, η t.val ∈ A t.val} := by
    convert MeasurableSet.biInter (us ++ s :: vs).finite_toSet.countable (fun t _ =>
      (hA t.val).preimage (measurable_pi_apply t.val)) using 1
    ext η
    simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_ofPred_eq]
  -- Reuse the chronological cut calculation on the strict future time set.
  have hcut := ordered_cylinder_cut_integral
    (fun (t u : Ioi r) h => p t.val u.val h) Q
    (future_law_ordered_formula p r (ω r) Q hQ) s us vs hu hv huv
    (fun t => A t.val) (fun t => hA t.val)
  rw [hrow, Measure.map_apply hmeas hD, setLIntegral_map hC hf hmeas]
  have hsplice (y : FuturePath E r) (t : Ioi r) : spliceFuture r ω y t.val = y t :=
    dite_eq_left t.property
  simp only [Set.preimage, Set.mem_ofPred_eq, hsplice]
  rw [← cylinderKernel_future p r A hA s vs hv]
  exact hcut

end ExtremeDecomposition

end
