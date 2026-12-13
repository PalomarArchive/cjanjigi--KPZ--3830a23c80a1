module

public import ExtremeDecomposition.Proofs.RationalStationaryInvariantFamily
public import ExtremeDecomposition.Proofs.InvariantBarycentres
public import ExtremeDecomposition.Provider.Core.Sufficiency.AllProbabilitiesIsSeparableClass

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology ProbabilityTheory

namespace ExtremeDecomposition

private theorem measurableSet_familyInvariantMeasures {Ω T : Type*}
    [MeasurableSpace Ω] [MeasurableSpace.CountablyGenerated Ω] [Countable T]
    (V : T → MarkovKernel Ω) : MeasurableSet (familyInvariantMeasures V) := by
  obtain ⟨C, hcount, hmeas, hsep⟩ :=
    all_probabilities_isSeparableClass_provider (Ω := Ω)
  -- Section 3.1 reduces equality of probabilities to countably many event tests.
  have hinvariant (t : T) (P : ProbabilityMeasure Ω) :
      IsInvariantMeasure (V t) P ↔
        ∀ A ∈ C, (P : Measure Ω) A = ∫⁻ x, (V t).val x A ∂(P : Measure Ω) := by
    constructor
    · exact fun h A hA => (h A (hmeas A hA)).2
    · intro h
      let : IsMarkovKernel (V t).val := (V t).property
      let : IsProbabilityMeasure ((P : Measure Ω).bind (V t).val) :=
        isProbabilityMeasure_bind (V t).val.aemeasurable
          (ae_of_all _ (fun x => (V t).property.isProbabilityMeasure x))
      let R : ProbabilityMeasure Ω := ⟨(P : Measure Ω).bind (V t).val, inferInstance⟩
      have heq : P = R := by
        apply hsep P (mem_univ _) R (mem_univ _)
        intro A hA
        exact (h A hA).trans
          (Measure.bind_apply (hmeas A hA) (V t).val.aemeasurable).symm
      intro A hA
      refine ⟨(V t).val.measurable_coe hA, ?_⟩
      exact (congrArg (fun Q : ProbabilityMeasure Ω => (Q : Measure Ω) A) heq).trans
        (Measure.bind_apply hA (V t).val.aemeasurable)
  -- Both sides of each invariance equation are measurable in the input law.
  have htest (t : T) (A : Set Ω) (hA : A ∈ C) :
      MeasurableSet {P : ProbabilityMeasure Ω |
        (P : Measure Ω) A = ∫⁻ x, (V t).val x A ∂(P : Measure Ω)} := by
    exact measurableSet_eq_fun
      ((Measure.measurable_coe (hmeas A hA)).comp measurable_subtype_coe)
      ((Measure.measurable_lintegral ((V t).val.measurable_coe (hmeas A hA))).comp
        measurable_subtype_coe)
  -- Intersect the determining equations over events and the countable kernel family.
  have hclass : familyInvariantMeasures V =
      ⋂ t : T, ⋂ A ∈ C, {P : ProbabilityMeasure Ω |
        (P : Measure Ω) A = ∫⁻ x, (V t).val x A ∂(P : Measure Ω)} := by
    ext P
    simp only [mem_iInter, mem_ofPred_eq]
    exact forall_congr' (fun t => hinvariant t P)
  rw [hclass]
  exact MeasurableSet.iInter (fun t => MeasurableSet.biInter hcount (htest t))

/-- Dynkin §12.1, with DY-E27: rational stationary Markov laws are closed
under barycentres and form a measurable class of probabilities. -/
theorem rationalTimeStationaryMarkovLaws_convex_measurable {E : Type*}
    [MeasurableSpace E] [StandardBorelSpace E] (p : ℝ≥0 → MarkovKernel E)
    (hp : IsMarkovTransitionFunction (rationalTimeTransitions p)) :
    IsConvexClass (rationalTimeStationaryMarkovLaws p) ∧
      MeasurableSet (rationalTimeStationaryMarkovLaws p) := by
  -- Sections 9.1 and 12.1 combine specification and shift invariance in one family.
  obtain ⟨spec, hθ, _, hclass⟩ := exists_rational_stationary_invariant_family p hp
  let V := Sum.elim (fun q : ℚ => spec.kernel (OrderDual.toDual q))
    (fun q : ℚ => shiftKernel (rationalTimeShift q) (hθ q))
  -- The barycentre calculation in §2.2 supplies the closure required by DY-E27.
  have hconvex : IsConvexClass (familyInvariantMeasures V) :=
    familyInvariantMeasures_isConvexClass V
  -- Countable determination of the bind equations supplies the measurable class.
  have hmeasurable : MeasurableSet (familyInvariantMeasures V) :=
    measurableSet_familyInvariantMeasures V
  rw [hclass]
  exact ⟨hconvex, hmeasurable⟩

end ExtremeDecomposition

end
