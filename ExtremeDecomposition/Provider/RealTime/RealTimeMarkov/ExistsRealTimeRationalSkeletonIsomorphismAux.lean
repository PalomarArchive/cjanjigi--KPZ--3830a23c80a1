module

public import ExtremeDecomposition.Provider.RealTime.RealTimeMarkov.RationalSkeletonMeasurable
public import ExtremeDecomposition.Provider.RealTime.RealTimeMarkov.RationalTimeTransitionsIsMarkovTransitionFunction
public import ExtremeDecomposition.Provider.RealTime.RealTimeMarkov.RationalTimeStationaryDistributionsEqRealTime
public import ExtremeDecomposition.Provider.RealTime.RealTimeMarkov.ExistsRealTimeStationaryMarkovIsomorphism
public import ExtremeDecomposition.Frozen.RealTime.RealTimeMarkov.RationalTimeStationaryMarkovLaws

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal ProbabilityTheory

namespace ExtremeDecomposition.RealTimeRationalSkeleton

variable {E : Type*} [MeasurableSpace E]

private theorem rectangle_measurable {S : Type*} (ts : List S)
    (A : S → Set E) (hA : ∀ t, MeasurableSet (A t)) :
    MeasurableSet {ω : S → E | ∀ t ∈ ts, ω t ∈ A t} := by
  have hevent : {ω : S → E | ∀ t ∈ ts, ω t ∈ A t} =
      ⋂ t ∈ ts, (fun ω => ω t) ⁻¹' A t := by
    ext ω
    simp only [mem_ofPred_eq, mem_iInter, mem_preimage]
  rw [hevent]
  exact ts.finite_toSet.measurableSet_biInter
    (fun t _ => (hA t).preimage (measurable_pi_apply t))

/-- Dynkin §9.2: rational restriction preserves each coordinate marginal. -/
theorem skeleton_marginal (P : ProbabilityMeasure (ℝ → E)) (q : ℚ) :
    (P.map rationalSkeleton).map (processCoordinate q) =
      P.map (processCoordinate (q : ℝ)) := by
  apply Subtype.ext
  change ((P : Measure (ℝ → E)).map rationalSkeleton).map (processCoordinate q) =
    (P : Measure (ℝ → E)).map (processCoordinate (q : ℝ))
  rw [Measure.map_map (show Measurable (processCoordinate (E := fun _ : ℚ => E) q)
    from measurable_pi_apply q) rationalSkeleton_measurable_provider]
  rfl

private theorem cast_chain (t : ℚ) (ts : List ℚ)
    (ht : (t :: ts).IsChain (· < ·)) :
    ((t : ℝ) :: ts.map (fun q : ℚ => (q : ℝ))).IsChain (· < ·) :=
  List.isChain_cons_map_of_isChain_cons _ (fun _ _ h => Rat.cast_lt.mpr h) ht

private theorem cast_cylinderKernel (p : ℝ≥0 → MarkovKernel E)
    (A : ℚ → Set E) (hA : ∀ q, MeasurableSet (A q))
    (B : ℝ → Set E) (hB : ∀ t, MeasurableSet (B t))
    (hBA : ∀ q : ℚ, B (q : ℝ) = A q)
    (t : ℚ) (ts : List ℚ) (ht : (t :: ts).IsChain (· < ·)) :
    cylinderKernel (realTimeTransitions p) B hB (t : ℝ)
        (ts.map (fun q : ℚ => (q : ℝ))) (cast_chain t ts ht) =
      cylinderKernel (rationalTimeTransitions p) A hA t ts ht := by
  induction ts generalizing t with
  | nil => rfl
  | cons u ts ih =>
    simp only [List.map_cons, cylinderKernel]
    rw [ih u ht.tail]
    simp only [hBA]
    rfl

/-- Dynkin (9.2), (9.4), and §9.2: a real Markov law restricts to the
ordered-cylinder formula for the rational transition function. -/
theorem skeleton_cylinder (p : ℝ≥0 → MarkovKernel E)
    (P : ProbabilityMeasure (ℝ → E)) (hP : P ∈ realTimeMarkovLaws p)
    (t : ℚ) (ts : List ℚ) (ht : (t :: ts).IsChain (· < ·))
    (A : ℚ → Set E) (hA : ∀ q, MeasurableSet (A q)) :
    (P.map rationalSkeleton : Measure (ℚ → E)) {ω | ∀ q ∈ t :: ts, ω q ∈ A q} =
      ∫⁻ x, cylinderKernel (rationalTimeTransitions p) A hA t ts ht x univ
        ∂(((P.map rationalSkeleton).map (processCoordinate t) : Measure E).restrict (A t)) := by
  classical
  -- Extend the rational events only to apply the real ordered-cylinder formula.
  let B : ℝ → Set E := Function.extend (fun q : ℚ => (q : ℝ)) A (fun _ => univ)
  have hBA (q : ℚ) : B (q : ℝ) = A q := Rat.cast_injective.extend_apply _ _ q
  have hB (r : ℝ) : MeasurableSet (B r) := by
    by_cases hr : ∃ q : ℚ, (q : ℝ) = r
    · obtain ⟨q, rfl⟩ := hr
      rw [hBA]
      exact hA q
    · rw [show B r = univ from Function.extend_apply' _ _ r hr]
      exact MeasurableSet.univ
  have hc := (markovLaw_ordered_cylinder (realTimeTransitions p) P hP
    (t : ℝ) (ts.map (fun q : ℚ => (q : ℝ))) (cast_chain t ts ht) B hB).2
  have hevent : rationalSkeleton ⁻¹' {ω : ℚ → E | ∀ q ∈ t :: ts, ω q ∈ A q} =
      {ω : ℝ → E | ∀ r ∈ (t : ℝ) :: ts.map (fun q : ℚ => (q : ℝ)), ω r ∈ B r} := by
    ext ω
    simp only [mem_preimage, mem_ofPred_eq, List.mem_cons, List.mem_map,
      forall_eq_or_imp, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
      rationalSkeleton, hBA]
  -- The gaps and all transition factors are unchanged by the rational cast.
  rw [ProbabilityMeasure.toMeasure_map,
    Measure.map_apply rationalSkeleton_measurable_provider
      (rectangle_measurable (t :: ts) A hA), hevent, hc,
    cast_cylinderKernel p A hA B hB hBA t ts ht, hBA t, skeleton_marginal]

/-- Dynkin §9.2 and §12.1: restriction is Markov and intertwines the rational shifts. -/
theorem skeleton_mem [StandardBorelSpace E] (p : ℝ≥0 → MarkovKernel E)
    (hp : IsMeasurableMarkovSemigroup p) (P : realTimeStationaryMarkovLaws p) :
    P.val.map rationalSkeleton ∈ rationalTimeStationaryMarkovLaws p := by
  -- The ordered-cylinder converse gives the rational Markov property.
  have hmarkov : P.val.map rationalSkeleton ∈ markovLaws (rationalTimeTransitions p) :=
    mem_markovLaws_of_ordered_cylinders_arbitrary _
      (rationalTimeTransitions_isMarkovTransitionFunction_provider p hp) _
      (skeleton_cylinder p P.val P.property.1)
  refine ⟨hmarkov, fun q => ?_⟩
  have hshift : Measurable (rationalTimeShift (E := E) q) :=
    measurable_pi_iff.mpr (fun s => measurable_pi_apply (s + q))
  -- Rational restriction commutes with the corresponding real shift.
  refine ⟨hshift, ?_⟩
  change ((P.val : Measure (ℝ → E)).map rationalSkeleton).map (rationalTimeShift q) =
    (P.val : Measure (ℝ → E)).map rationalSkeleton
  calc
    _ = ((P.val : Measure (ℝ → E)).map (realTimeShift (q : ℝ))).map rationalSkeleton := by
      rw [Measure.map_map hshift rationalSkeleton_measurable_provider,
        Measure.map_map rationalSkeleton_measurable_provider (P.property.2 (q : ℝ)).measurable]
      congr 1
      funext ω s
      change ω ((s + q : ℚ) : ℝ) = ω ((s : ℝ) + (q : ℝ))
      rw [Rat.cast_add]
    _ = _ := by rw [(P.property.2 (q : ℝ)).map_eq]

/-- Dynkin §12.2: stationarity makes the rational one-time marginals constant. -/
theorem marginal_eq (p : ℝ≥0 → MarkovKernel E)
    (P : rationalTimeStationaryMarkovLaws p) (q : ℚ) :
    P.val.map (processCoordinate q) = P.val.map (processCoordinate 0) := by
  apply Subtype.ext
  change (P.val : Measure (ℚ → E)).map (processCoordinate q) =
    (P.val : Measure (ℚ → E)).map (processCoordinate 0)
  calc
    _ = ((P.val : Measure (ℚ → E)).map (rationalTimeShift q)).map (processCoordinate 0) := by
      rw [Measure.map_map (show Measurable (processCoordinate (E := fun _ : ℚ => E) 0)
        from measurable_pi_apply 0) (P.property.2 q).measurable]
      congr 1
      funext ω
      change ω q = ω (0 + q)
      rw [zero_add]
    _ = _ := by rw [(P.property.2 q).map_eq]

/-- Dynkin §12.2: the time-zero marginal of a rational stationary law is
stationary for the real semigroup, by the measurable rational-to-real bridge. -/
theorem marginal_mem [StandardBorelSpace E] (p : ℝ≥0 → MarkovKernel E)
    (hp : IsMeasurableMarkovSemigroup p) (P : rationalTimeStationaryMarkovLaws p) :
    P.val.map (processCoordinate 0) ∈ realTimeStationaryDistributions p := by
  let ν := P.val.map (processCoordinate 0)
  have hpos (q : ℚ) (hq : 0 < q) :
      (ν : Measure E).bind (p ⟨(q : ℝ), (Rat.cast_pos.mpr hq).le⟩).val = ν := by
    have h := markovLaw_marginal_bind (rationalTimeTransitions p) P.val P.property.1
      (s := 0) (t := q) hq
    rw [marginal_eq p P q] at h
    simpa only [rationalTimeTransitions, Rat.cast_zero, sub_zero] using h
  -- At zero use composition with time one; p₀ need not be the identity.
  have hone : (ν : Measure E).bind (p 1).val = ν := by
    have htime : (⟨((1 : ℚ) : ℝ), (Rat.cast_pos.mpr (zero_lt_one : (0 : ℚ) < 1)).le⟩ :
        ℝ≥0) = 1 := Subtype.ext Rat.cast_one
    exact (congrArg (fun r : ℝ≥0 => (ν : Measure E).bind (p r).val) htime).symm.trans
      (hpos 1 zero_lt_one)
  have hzero : (ν : Measure E).bind (p 0).val = ν := by
    calc
      _ = ((ν : Measure E).bind (p 1).val).bind (p 0).val := by rw [hone]
      _ = (ν : Measure E).bind (fun x => ((p 1).val x).bind (p 0).val) :=
        Measure.bind_bind (p 1).val.aemeasurable (p 0).val.aemeasurable
      _ = (ν : Measure E).bind (p (1 + 0)).val := by rw [hp.1 1 0]; rfl
      _ = ν := by simpa only [add_zero] using hone
  have hrat : ν ∈ rationalTimeStationaryDistributions p := by
    intro q hq A hA
    refine ⟨(p _).val.measurable_coe hA, ?_⟩
    have hbind : (ν : Measure E).bind
        (p ⟨(q : ℝ), Rat.cast_nonneg.mpr hq⟩).val = ν := by
      rcases eq_or_lt_of_le hq with h | h
      · subst q
        have htime : (⟨((0 : ℚ) : ℝ), Rat.cast_nonneg.mpr (le_refl (0 : ℚ))⟩ :
            ℝ≥0) = 0 := Subtype.ext Rat.cast_zero
        rw [htime]
        exact hzero
      · exact hpos q h
    exact (congrArg (fun m : Measure E => m A) hbind).symm.trans
      (Measure.bind_apply hA (p _).val.aemeasurable)
  -- The sealed bridge upgrades the same marginal, without a continuity premise.
  rw [rationalTimeStationaryDistributions_eq_realTime_provider p hp] at hrat
  exact hrat

end ExtremeDecomposition.RealTimeRationalSkeleton

end
