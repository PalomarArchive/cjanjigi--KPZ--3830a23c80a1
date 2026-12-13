module

public import ExtremeDecomposition.Frozen.Core.Barycentre.IsConvexMeasurableIsomorphism
public import ExtremeDecomposition.Provider.RealTime.RealTimeMarkov.ExistsUniqueRealTimeStationaryMarkovLaw
public import ExtremeDecomposition.Proofs.MarkovMarginalBind
public import ExtremeDecomposition.Proofs.BarycentreBind

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal ProbabilityTheory

namespace ExtremeDecomposition

variable {E : Type*} [MeasurableSpace E]

private theorem stationary_marginal_eq (p : ℝ≥0 → MarkovKernel E)
    (P : realTimeStationaryMarkovLaws p) (t : ℝ) :
    P.val.map (processCoordinate t) = P.val.map (processCoordinate 0) := by
  have hcoord : Measurable (processCoordinate (E := fun _ : ℝ => E) 0) :=
    measurable_pi_apply 0
  -- The time-t observation is the time-zero observation after shifting by t.
  apply Subtype.ext
  change (P.val : Measure (ℝ → E)).map (processCoordinate t) =
    (P.val : Measure (ℝ → E)).map (processCoordinate 0)
  calc
    _ = ((P.val : Measure (ℝ → E)).map (realTimeShift t)).map
        (processCoordinate 0) := by
      rw [Measure.map_map hcoord (P.property.2 t).measurable]
      congr 1
      funext ω
      change ω t = ω (0 + t)
      rw [zero_add]
    _ = _ := by rw [(P.property.2 t).map_eq]

private theorem stationary_marginal_invariant (p : ℝ≥0 → MarkovKernel E)
    (hp : IsMeasurableMarkovSemigroup p) (P : realTimeStationaryMarkovLaws p) :
    P.val.map (processCoordinate 0) ∈ realTimeStationaryDistributions p := by
  let ν := P.val.map (processCoordinate 0)
  -- Formula (9.4) and constant marginals give invariance at every positive time.
  have hpos (t : ℝ≥0) (ht : 0 < t) : (ν : Measure E).bind (p t).val = ν := by
    have h := markovLaw_marginal_bind (realTimeTransitions p) P.val P.property.1
      (s := 0) (t := (t : ℝ)) (show 0 < (t : ℝ) from ht)
    rw [stationary_marginal_eq p P (t : ℝ)] at h
    have hgap : (⟨(t : ℝ) - 0, sub_nonneg.mpr t.property⟩ : ℝ≥0) = t :=
      Subtype.ext (sub_zero _)
    change (ν : Measure E).bind (p ⟨(t : ℝ) - 0, sub_nonneg.mpr t.property⟩).val = ν at h
    rw [hgap] at h
    exact h
  have hone := hpos 1 zero_lt_one
  -- No identity at zero is assumed: compose the invariant law at time one with p₀.
  have hzero : (ν : Measure E).bind (p 0).val = ν := by
    calc
      _ = ((ν : Measure E).bind (p 1).val).bind (p 0).val := by rw [hone]
      _ = (ν : Measure E).bind (fun x => ((p 1).val x).bind (p 0).val) :=
        Measure.bind_bind (p 1).val.measurable.aemeasurable
          (p 0).val.measurable.aemeasurable
      _ = (ν : Measure E).bind (p (1 + 0)).val := by rw [hp.1 1 0]; rfl
      _ = ν := by simpa only [add_zero] using hone
  intro t A hA
  refine ⟨(p t).val.measurable_coe hA, ?_⟩
  have ht : (ν : Measure E).bind (p t).val = ν := by
    rcases eq_or_lt_of_le t.property with ht | ht
    · have : t = 0 := Subtype.ext ht.symm
      subst t
      exact hzero
    · exact hpos t ht
  exact (congrArg (fun m : Measure E => m A) ht).symm.trans
    (Measure.bind_apply hA (p t).val.measurable.aemeasurable)

private theorem ordered_rectangle_measurable (ts : List ℝ)
    (A : ℝ → Set E) (hA : ∀ t, MeasurableSet (A t)) :
    MeasurableSet {ω : ℝ → E | ∀ t ∈ ts, ω t ∈ A t} := by
  have hevent : {ω : ℝ → E | ∀ t ∈ ts, ω t ∈ A t} =
      ⋂ t ∈ ts, (fun ω => ω t) ⁻¹' A t := by ext ω; simp only [mem_ofPred_eq,
        mem_iInter, mem_preimage]
  rw [hevent]
  exact ts.finite_toSet.measurableSet_biInter
    (fun t _ => (hA t).preimage (measurable_pi_apply t))

private theorem stationary_cylinder (p : ℝ≥0 → MarkovKernel E)
    (ν : ProbabilityMeasure E) (P : ProbabilityMeasure (ℝ → E))
    (hP : IsRealTimeStationaryMarkovLaw p ν P)
    (t : ℝ) (ts : List ℝ) (ht : (t :: ts).IsChain (· < ·))
    (A : ℝ → Set E) (hA : ∀ s, MeasurableSet (A s)) :
    (P : Measure (ℝ → E)) {ω | ∀ s ∈ t :: ts, ω s ∈ A s} =
      ∫⁻ x, (A t).indicator
        (fun x => cylinderKernel (realTimeTransitions p) A hA t ts ht x univ) x
        ∂(ν : Measure E) := by
  -- The constant entrance marginal turns (9.4) into the §12.2 cylinder formula.
  rw [lintegral_indicator (hA t)]
  have hc := (markovLaw_ordered_cylinder (realTimeTransitions p) P hP.1.1
    t ts ht A hA).2
  rw [hP.2 t] at hc
  exact hc

private theorem stationary_lift_measurable (p : ℝ≥0 → MarkovKernel E)
    (F : realTimeStationaryDistributions p → realTimeStationaryMarkovLaws p)
    (hF : ∀ ν, IsRealTimeStationaryMarkovLaw p ν.val (F ν).val) :
    Measurable F := by
  apply Measurable.subtype_mk
  apply measurable_of_ordered_cylinder_eval
  intro ts ht A hA
  cases ts with
  | nil =>
    simpa only [List.not_mem_nil, IsEmpty.forall_iff, implies_true, ofPred_true,
      measure_univ] using (measurable_const : Measurable
        (fun _ : realTimeStationaryDistributions p => (1 : ℝ≥0∞)))
  | cons t ts =>
    have hf : Measurable ((A t).indicator
        (fun x => cylinderKernel (realTimeTransitions p) A hA t ts ht x univ)) :=
      ((cylinderKernel (realTimeTransitions p) A hA t ts ht).measurable_coe
        MeasurableSet.univ).indicator (hA t)
    have hm : Measurable (fun ν : realTimeStationaryDistributions p =>
        ∫⁻ x, (A t).indicator
          (fun x => cylinderKernel (realTimeTransitions p) A hA t ts ht x univ) x
          ∂(ν.val : Measure E)) := (Measure.measurable_lintegral hf).comp
      (measurable_subtype_coe.comp measurable_subtype_coe)
    convert hm using 1
    funext ν
    exact stationary_cylinder p ν.val (F ν).val (hF ν) t ts ht A hA

private theorem stationary_lift_preserves (p : ℝ≥0 → MarkovKernel E)
    (F : realTimeStationaryDistributions p → realTimeStationaryMarkovLaws p)
    (hF : ∀ ν, IsRealTimeStationaryMarkovLaw p ν.val (F ν).val)
    (hFmeas : Measurable F) :
    PreservesConvexStructure (realTimeStationaryDistributions p)
      (realTimeStationaryMarkovLaws p) F := by
  refine ⟨hFmeas, ?_⟩
  intro μ ν hν
  have hrows : Measurable (fun η : realTimeStationaryDistributions p =>
      ((F η).val : Measure (ℝ → E))) :=
    measurable_subtype_coe.comp (measurable_subtype_coe.comp hFmeas)
  let Q : ProbabilityMeasure (ℝ → E) :=
    ⟨(μ : Measure _).bind (fun η => ((F η).val : Measure (ℝ → E))),
      isProbabilityMeasure_bind hrows.aemeasurable
        (Eventually.of_forall fun _ => inferInstance)⟩
  have hQ : Q = (F ν).val := by
    apply eq_of_ordered_cylinder_eq
    intro ts ht A hA
    cases ts with
    | nil => simp only [List.not_mem_nil, IsEmpty.forall_iff, implies_true,
        ofPred_true, measure_univ]
    | cons t ts =>
      let f : E → ℝ≥0∞ := (A t).indicator
        (fun x => cylinderKernel (realTimeTransitions p) A hA t ts ht x univ)
      have hf : Measurable f :=
        ((cylinderKernel (realTimeTransitions p) A hA t ts ht).measurable_coe
          MeasurableSet.univ).indicator (hA t)
      change ((μ : Measure _).bind
        (fun η : realTimeStationaryDistributions p => ((F η).val : Measure (ℝ → E))))
        {ω | ∀ s ∈ t :: ts, ω s ∈ A s} = _
      rw [Measure.bind_apply (ordered_rectangle_measurable (t :: ts) A hA)
        hrows.aemeasurable, stationary_cylinder p ν.val (F ν).val (hF ν)]
      simp_rw [stationary_cylinder p _ _ (hF _) t ts ht A hA]
      change (∫⁻ η : realTimeStationaryDistributions p,
        ∫⁻ x, f x ∂(η.val : Measure E) ∂(μ : Measure (realTimeStationaryDistributions p))) =
        ∫⁻ x, f x ∂(ν.val : Measure E)
      rw [(isBarycentre_iff_eq_bind_provider _ μ ν.val).1 hν]
      exact (Measure.lintegral_bind
        (measurable_subtype_coe.comp measurable_subtype_coe).aemeasurable
        hf.aemeasurable).symm
  intro B hB
  have heval : Measurable (fun R : realTimeStationaryMarkovLaws p =>
      (R.val : Measure (ℝ → E)) B) :=
    (Measure.measurable_coe hB).comp
      (measurable_subtype_coe.comp measurable_subtype_coe)
  refine ⟨heval, ?_⟩
  rw [ProbabilityMeasure.toMeasure_map, lintegral_map heval hFmeas]
  rw [← hQ]
  exact Measure.bind_apply hB hrows.aemeasurable

/-- Dynkin §12.2: stationary state distributions and stationary real-time Markov
path laws are measurably isomorphic, preserving arbitrary barycentres. -/
theorem exists_realTimeStationaryMarkov_isomorphism_provider {E : Type*} [MeasurableSpace E]
    [StandardBorelSpace E] (p : ℝ≥0 → MarkovKernel E)
    (hp : IsMeasurableMarkovSemigroup p) :
    ∃ T : realTimeStationaryDistributions p ≃ realTimeStationaryMarkovLaws p,
      IsConvexMeasurableIsomorphism (realTimeStationaryDistributions p)
        (realTimeStationaryMarkovLaws p) T ∧
      ∀ ν : realTimeStationaryDistributions p,
        IsRealTimeStationaryMarkovLaw p ν.val (T ν).val := by
  classical
  -- Choose the unique constant-entrance path law supplied by §12.2.
  have hex := existsUnique_realTimeStationaryMarkovLaw_provider p hp
  let F : realTimeStationaryDistributions p → realTimeStationaryMarkovLaws p :=
    fun ν => ⟨(hex ν).exists.choose, (hex ν).exists.choose_spec.1⟩
  have hF (ν : realTimeStationaryDistributions p) :
      IsRealTimeStationaryMarkovLaw p ν.val (F ν).val := (hex ν).exists.choose_spec
  let G : realTimeStationaryMarkovLaws p → realTimeStationaryDistributions p :=
    fun P => ⟨P.val.map (processCoordinate 0), stationary_marginal_invariant p hp P⟩
  have hG (P : realTimeStationaryMarkovLaws p) :
      IsRealTimeStationaryMarkovLaw p (G P).val P.val :=
    ⟨P.property, stationary_marginal_eq p P⟩
  have hleft (ν : realTimeStationaryDistributions p) : G (F ν) = ν :=
    Subtype.ext ((hF ν).2 0)
  have hright (P : realTimeStationaryMarkovLaws p) : F (G P) = P := by
    apply Subtype.ext
    exact (hex (G P)).unique (hF (G P)) (hG P)
  let T : realTimeStationaryDistributions p ≃ realTimeStationaryMarkovLaws p :=
    ⟨F, G, hleft, hright⟩
  -- Ordered cylinder evaluations are measurable functions of the entrance law.
  have hFmeas : Measurable F := stationary_lift_measurable p F hF
  have hGmeas : Measurable G := by
    have hm : Measurable (fun P : realTimeStationaryMarkovLaws p =>
        (P.val : Measure (ℝ → E)).map (processCoordinate 0)) :=
      (Measure.measurable_map (processCoordinate (E := fun _ : ℝ => E) 0)
      (measurable_pi_apply 0)).comp
        (measurable_subtype_coe.comp measurable_subtype_coe)
    exact hm.subtype_mk.subtype_mk
  -- Mixing the forward lifts gives the lift of the state barycentre, on cylinders.
  have hforward : PreservesConvexStructure (realTimeStationaryDistributions p)
      (realTimeStationaryMarkovLaws p) T := stationary_lift_preserves p F hF hFmeas
  -- The inverse preserves barycentres by evaluating at the time-zero coordinate.
  have hbackward : PreservesConvexStructure (realTimeStationaryMarkovLaws p)
      (realTimeStationaryDistributions p) T.symm := by
    refine ⟨hGmeas, ?_⟩
    intro μ P hP
    change IsBarycentre (realTimeStationaryDistributions p) (μ.map G) (G P).val
    intro A hA
    have heval : Measurable (fun ν : realTimeStationaryDistributions p =>
        (ν.val : Measure E) A) :=
      (Measure.measurable_coe hA).comp
        (measurable_subtype_coe.comp measurable_subtype_coe)
    have hcoord : Measurable (processCoordinate (E := fun _ : ℝ => E) 0) :=
      measurable_pi_apply 0
    refine ⟨heval, ?_⟩
    rw [ProbabilityMeasure.toMeasure_map (ν := μ) (f := G), lintegral_map heval hGmeas]
    change (P.val.map (processCoordinate 0) : Measure E) A =
      ∫⁻ R : realTimeStationaryMarkovLaws p,
        (R.val.map (processCoordinate 0) : Measure E) A
          ∂(μ : Measure (realTimeStationaryMarkovLaws p))
    simp_rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply hcoord hA]
    exact (hP _ (hA.preimage hcoord)).2
  exact ⟨T, ⟨hforward, hbackward⟩, hF⟩

end ExtremeDecomposition

end
