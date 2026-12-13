module

public import ExtremeDecomposition.Frozen.Core.Barycentre.IsConvexMeasurableIsomorphism
public import ExtremeDecomposition.Provider.Markov.StationaryMarkov.ExistsStationaryMarkovIsomorphismAux
public import ExtremeDecomposition.Provider.Markov.StationaryMarkov.ExistsUniqueStationaryMarkovLaw
public import ExtremeDecomposition.Proofs.BarycentreBind

/-!
Dynkin §12.2: the constant entrance law gives the forward correspondence from
stationary distributions to stationary Markov laws. Ordered cylinders show
measurability and preservation of arbitrary barycentres. The inverse takes
the time-zero marginal.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace ExtremeDecomposition

variable {E : Type*} [MeasurableSpace E]

private theorem ordered_rectangle_measurable (ts : List ℤ)
    (A : ℤ → Set E) (hA : ∀ t, MeasurableSet (A t)) :
    MeasurableSet {ω : ℤ → E | ∀ t ∈ ts, ω t ∈ A t} := by
  exact MeasurableSet.pi ts.finite_toSet.countable (fun t _ => hA t)

variable [StandardBorelSpace E]

private theorem stationary_cylinder (p : MarkovKernel E) (ν : stationaryDistributions p)
    (P : ProbabilityMeasure (ℤ → E)) (hP : IsStationaryMarkovLaw p ν.val P)
    (t : ℤ) (ts : List ℤ) (ht : (t :: ts).IsChain (· < ·))
    (A : ℤ → Set E) (hA : ∀ s, MeasurableSet (A s)) :
    (P : Measure (ℤ → E)) {ω | ∀ s ∈ t :: ts, ω s ∈ A s} =
      ∫⁻ x, (A t).indicator
        (fun x => cylinderKernel (discreteTransitions p) A hA t ts ht x univ) x
        ∂(ν.val : Measure E) := by
  -- Write the constant-entrance formula (10.1), h = 1, as a full-space integral.
  rw [lintegral_indicator (hA t)]
  exact (stationaryMarkovLaw_cylinder_provider p ν P hP t ts ht A hA).2

private theorem stationary_lift_measurable (p : MarkovKernel E)
    (F : stationaryDistributions p → stationaryMarkovLaws p)
    (hF : ∀ ν, IsStationaryMarkovLaw p ν.val (F ν).val) :
    Measurable F := by
  -- Extend measurable ordered-cylinder evaluations to the path-law Giry field.
  apply Measurable.subtype_mk
  apply measurable_of_ordered_cylinder_eval
  intro ts ht A hA
  cases ts with
  | nil =>
    simpa only [List.not_mem_nil, IsEmpty.forall_iff, implies_true, ofPred_true,
      measure_univ] using (measurable_const : Measurable
        (fun _ : stationaryDistributions p => (1 : ℝ≥0∞)))
  | cons t ts =>
    have hf : Measurable ((A t).indicator
        (fun x => cylinderKernel (discreteTransitions p) A hA t ts ht x univ)) :=
      ((cylinderKernel (discreteTransitions p) A hA t ts ht).measurable_coe
        MeasurableSet.univ).indicator (hA t)
    have hm : Measurable (fun ν : stationaryDistributions p =>
        ∫⁻ x, (A t).indicator
          (fun x => cylinderKernel (discreteTransitions p) A hA t ts ht x univ) x
          ∂(ν.val : Measure E)) := (Measure.measurable_lintegral hf).comp
      (measurable_subtype_coe.comp measurable_subtype_coe)
    convert hm using 1
    funext ν
    exact stationary_cylinder p ν (F ν).val (hF ν) t ts ht A hA

private theorem stationary_lift_preserves (p : MarkovKernel E)
    (F : stationaryDistributions p → stationaryMarkovLaws p)
    (hF : ∀ ν, IsStationaryMarkovLaw p ν.val (F ν).val)
    (hFmeas : Measurable F) :
    PreservesConvexStructure (stationaryDistributions p) (stationaryMarkovLaws p) F := by
  refine ⟨hFmeas, ?_⟩
  intro μ ν hν
  have hrows : Measurable (fun η : stationaryDistributions p =>
      ((F η).val : Measure (ℤ → E))) :=
    measurable_subtype_coe.comp (measurable_subtype_coe.comp hFmeas)
  -- Form the mixture of the path laws of the component stationary distributions.
  let Q : ProbabilityMeasure (ℤ → E) :=
    ⟨(μ : Measure _).bind (fun η => ((F η).val : Measure (ℤ → E))),
      isProbabilityMeasure_bind hrows.aemeasurable
        (Filter.Eventually.of_forall fun _ => inferInstance)⟩
  have hQ : Q = (F ν).val := by
    -- On each cylinder, mixing the entrance marginals commutes with (10.1).
    apply eq_of_ordered_cylinder_eq
    intro ts ht A hA
    cases ts with
    | nil => simp only [List.not_mem_nil, IsEmpty.forall_iff, implies_true,
        ofPred_true, measure_univ]
    | cons t ts =>
      let f : E → ℝ≥0∞ := (A t).indicator
        (fun x => cylinderKernel (discreteTransitions p) A hA t ts ht x univ)
      have hf : Measurable f :=
        ((cylinderKernel (discreteTransitions p) A hA t ts ht).measurable_coe
          MeasurableSet.univ).indicator (hA t)
      change ((μ : Measure _).bind
        (fun η : stationaryDistributions p => ((F η).val : Measure (ℤ → E))))
        {ω | ∀ s ∈ t :: ts, ω s ∈ A s} = _
      rw [Measure.bind_apply (ordered_rectangle_measurable (t :: ts) A hA)
        hrows.aemeasurable, stationary_cylinder p ν (F ν).val (hF ν)]
      simp_rw [stationary_cylinder p _ _ (hF _) t ts ht A hA]
      change (∫⁻ η : stationaryDistributions p,
        ∫⁻ x, f x ∂(η.val : Measure E) ∂(μ : Measure (stationaryDistributions p))) =
        ∫⁻ x, f x ∂(ν.val : Measure E)
      rw [(isBarycentre_iff_eq_bind_provider _ μ ν.val).1 hν]
      exact (Measure.lintegral_bind
        (measurable_subtype_coe.comp measurable_subtype_coe).aemeasurable
        hf.aemeasurable).symm
  -- Equality of path laws extends the mixture identity to every measurable event.
  intro B hB
  have heval : Measurable (fun R : stationaryMarkovLaws p =>
      (R.val : Measure (ℤ → E)) B) :=
    (Measure.measurable_coe hB).comp
      (measurable_subtype_coe.comp measurable_subtype_coe)
  refine ⟨heval, ?_⟩
  rw [ProbabilityMeasure.toMeasure_map, lintegral_map heval hFmeas]
  rw [← hQ]
  exact Measure.bind_apply hB hrows.aemeasurable

/-- Dynkin §12.2: stationary distributions and stationary Markov path laws are
measurably isomorphic, preserving arbitrary barycentres in both directions. -/
theorem exists_stationaryMarkov_isomorphism_provider {E : Type*} [MeasurableSpace E]
    [StandardBorelSpace E] (p : MarkovKernel E) :
    ∃ T : stationaryDistributions p ≃ stationaryMarkovLaws p,
      IsConvexMeasurableIsomorphism (stationaryDistributions p) (stationaryMarkovLaws p) T ∧
        ∀ ν : stationaryDistributions p, IsStationaryMarkovLaw p ν.val (T ν).val := by
  classical
  -- Choose the unique law of the constant entrance family, as in §12.2.
  have hex := existsUnique_stationaryMarkovLaw_provider p
  let F : stationaryDistributions p → stationaryMarkovLaws p :=
    fun ν => ⟨(hex ν).exists.choose, (hex ν).exists.choose_spec.1⟩
  have hF (ν : stationaryDistributions p) :
      IsStationaryMarkovLaw p ν.val (F ν).val := (hex ν).exists.choose_spec
  -- The inverse reads the time-zero marginal; (9.4) gives its stationarity.
  let G : stationaryMarkovLaws p → stationaryDistributions p :=
    fun P => ⟨P.val.map (processCoordinate 0), stationaryMarkovLaw_zero_marginal_mem p P⟩
  have hG (P : stationaryMarkovLaws p) : IsStationaryMarkovLaw p (G P).val P.val :=
    ⟨P.property, stationaryMarkovLaw_marginal_eq_zero p P⟩
  have hleft (ν : stationaryDistributions p) : G (F ν) = ν :=
    Subtype.ext ((hF ν).2 0)
  have hright (P : stationaryMarkovLaws p) : F (G P) = P := by
    apply Subtype.ext
    exact (hex (G P)).unique (hF (G P)) (hG P)
  let T : stationaryDistributions p ≃ stationaryMarkovLaws p := ⟨F, G, hleft, hright⟩
  -- Cylinder evaluations prove forward measurability and barycentre preservation.
  have hFmeas : Measurable F := stationary_lift_measurable p F hF
  have hforward : PreservesConvexStructure (stationaryDistributions p)
      (stationaryMarkovLaws p) T := stationary_lift_preserves p F hF hFmeas
  -- The inverse preserves barycentres by marginal pushforward.
  have hbackward : PreservesConvexStructure (stationaryMarkovLaws p)
      (stationaryDistributions p) T.symm :=
    stationaryMarkovLaw_zero_marginal_preservesConvexStructure p
  exact ⟨T, ⟨hforward, hbackward⟩, hF⟩

end ExtremeDecomposition

end
