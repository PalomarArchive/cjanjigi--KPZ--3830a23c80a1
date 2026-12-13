module

public import PathLaws.Measure.BorelEvaluation
public import PathLaws.Topology.CountablePiBasis
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.MeasureTheory.Measure.GiryMonad

/-! The weak Borel field on probability measures and its countable foundations, used in `1to1`. -/

@[expose] public section

open MeasureTheory TopologicalSpace Set Topology

open scoped NNReal ENNReal BoundedContinuousFunction

namespace PathLaws

/-- The weak topology of probabilities on a separable metric Borel space is second countable.
This supplies the countable-coordinate reduction used in `1to1`. -/
theorem probabilityMeasure_secondCountableTopology
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SeparableSpace X] : SecondCountableTopology (ProbabilityMeasure X) := by
  classical
  -- The common countable pi-system refines every open neighborhood.
  let S := countablePiBasis X
  let : Countable S := (countable_countablePiBasis X).to_subtype
  have hU : ∀ s : S, IsOpen (s : Set X) :=
    fun s => (isTopologicalBasis_countablePiBasis X).isOpen s.property
  have hpi : IsPiSystem S := isPiSystem_countablePiBasis X
  have hsmall : ∀ u : Set X, IsOpen u → ∀ x ∈ u, ∃ s ∈ S, s ∈ 𝓝 x ∧ s ⊆ u :=
    fun _ hu _ hx => exists_countablePiBasis_subset X hu hx
  -- The countable evaluation topology is finer than the weak topology.
  let e : ProbabilityMeasure X → (S → ℝ≥0) := fun P s => P (s : Set X)
  let t := TopologicalSpace.induced e inferInstance
  have ht : @SecondCountableTopology (ProbabilityMeasure X) t :=
    secondCountableTopology_induced _ _ e
  let : TopologicalSpace (ProbabilityMeasure X) := ProbabilityMeasure.instTopologicalSpace
  have hc : @Continuous (ProbabilityMeasure X) (ProbabilityMeasure X) t ProbabilityMeasure.instTopologicalSpace id := by
    let : TopologicalSpace (ProbabilityMeasure X) := t
    have hi : @Continuous (ProbabilityMeasure X) (S → ℝ≥0) t _ e :=
      continuous_induced_dom
    apply @SeqContinuous.continuous _ _ t ProbabilityMeasure.instTopologicalSpace _ id
    intro p P hp
    apply hpi.tendsto_probabilityMeasure_of_tendsto_of_mem
      (fun s hs => (hU ⟨s, hs⟩).measurableSet) hsmall
    intro s hs
    exact (continuous_apply (⟨s, hs⟩ : S)).continuousAt.tendsto.comp (hi.continuousAt.tendsto.comp hp)
  have hs : SeparableSpace (ProbabilityMeasure X) :=
    @DenseRange.separableSpace _ _ t (by let : TopologicalSpace (ProbabilityMeasure X) := t; infer_instance)
      ProbabilityMeasure.instTopologicalSpace id Function.surjective_id.denseRange hc
  let : MetricSpace (ProbabilityMeasure X) := TopologicalSpace.metrizableSpaceMetric _
  exact UniformSpace.secondCountable_of_separable _

/-- Weak Borel sets include the native evaluation sigma algebra of probability measures.
This is the evaluation direction of the probability-measurability bridge used in `1to1`. -/
theorem probabilityMeasure_measurableSpace_le_borel
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace.SeparableSpace X] :
    (inferInstance : MeasurableSpace (ProbabilityMeasure X)) ≤
      borel (ProbabilityMeasure X) := by
  -- Regard the identity family as a family on the weak Borel space.
  let : MeasurableSpace (ProbabilityMeasure X) := borel (ProbabilityMeasure X)
  let : BorelSpace (ProbabilityMeasure X) := ⟨rfl⟩
  have heval := measurable_probabilityMeasure_apply_of_continuous
    (fun P : ProbabilityMeasure X => P) continuous_id
  -- Evaluation measurability gives measurability into the native measure subtype.
  have hmeasure : Measurable (fun P : ProbabilityMeasure X => P.toMeasure) :=
    Measure.measurable_of_measurable_coe _ heval
  exact hmeasure.subtype_mk

/-- The native evaluation sigma algebra on probabilities equals the weak Borel sigma algebra.
This is the probability-measurability bridge used in `1to1`. -/
theorem probabilityMeasure_borel_eq
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [SeparableSpace X] :
    (inferInstance : MeasurableSpace (ProbabilityMeasure X)) =
      borel (ProbabilityMeasure X) := by
  -- Weak metrizability and a countable evaluation family give second countability.
  have : SecondCountableTopology (ProbabilityMeasure X) :=
    probabilityMeasure_secondCountableTopology
  let I : (X →ᵇ ℝ≥0) → ProbabilityMeasure X → ℝ≥0∞ :=
    fun f P => ∫⁻ x, f x ∂(P : Measure X)
  let S : Set (Set (ProbabilityMeasure X)) :=
    {s | ∃ (f : X →ᵇ ℝ≥0) (u : Set ℝ≥0∞), IsOpen u ∧ s = I f ⁻¹' u}
  -- Bounded continuous test integrals generate precisely the weak topology.
  have htop : (inferInstance : TopologicalSpace (ProbabilityMeasure X)) =
      TopologicalSpace.generateFrom S := by
    apply le_antisymm
    · apply le_generateFrom
      rintro _ ⟨f, u, hu, rfl⟩
      exact hu.preimage (ProbabilityMeasure.continuous_lintegral_boundedContinuousFunction f)
    · apply continuous_id_iff_le.mp
      let : TopologicalSpace (ProbabilityMeasure X) := TopologicalSpace.generateFrom S
      apply ProbabilityMeasure.continuous_iff_forall_continuous_lintegral.mpr
      intro f
      apply continuous_def.mpr
      intro u hu
      exact TopologicalSpace.isOpen_generateFrom_of_mem ⟨f, u, hu, rfl⟩
  -- Second countability reduces open unions of test cylinders to countable unions.
  apply le_antisymm probabilityMeasure_measurableSpace_le_borel
  rw [borel_eq_generateFrom_of_subbasis htop]
  apply MeasurableSpace.generateFrom_le
  rintro _ ⟨f, u, hu, rfl⟩
  have hI : Measurable (I f) :=
    (Measure.measurable_lintegral
      (ENNReal.continuous_coe.comp f.continuous).measurable).comp measurable_subtype_coe
  exact hI hu.measurableSet

end PathLaws
