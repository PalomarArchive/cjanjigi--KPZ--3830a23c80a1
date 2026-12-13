module

public import ExtremeDecomposition.Provider.RealTime.RealTimeMarkov.ExistsRealTimeRationalSkeletonIsomorphismAux

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal ProbabilityTheory

namespace ExtremeDecomposition

open RealTimeRationalSkeleton

private theorem rational_eq_of_marginal_eq {E : Type*} [MeasurableSpace E]
    (p : ℝ≥0 → MarkovKernel E) (P Q : rationalTimeStationaryMarkovLaws p)
    (h : P.val.map (processCoordinate 0) = Q.val.map (processCoordinate 0)) : P = Q := by
  apply Subtype.ext
  -- The common entrance marginal and (9.4) identify every ordered cylinder.
  apply eq_of_ordered_cylinder_eq
  intro ts ht A hA
  cases ts with
  | nil => simp only [List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      ofPred_true, measure_univ]
  | cons t ts =>
    rw [(markovLaw_ordered_cylinder _ P.val P.property.1 t ts ht A hA).2,
      (markovLaw_ordered_cylinder _ Q.val Q.property.1 t ts ht A hA).2,
      marginal_eq p P t, marginal_eq p Q t, h]

private theorem preserves_of_map {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (M : Set (ProbabilityMeasure Ω)) (N : Set (ProbabilityMeasure Ξ))
    (g : Ω → Ξ) (hg : Measurable g) (F : M → N)
    (hF : ∀ P, (F P).val = P.val.map g) : PreservesConvexStructure M N F := by
  have hFm : Measurable F := by
    apply Measurable.subtype_mk
    have hm : Measurable (fun P : M => (P.val : Measure Ω).map g) :=
      (Measure.measurable_map g hg).comp
        (measurable_subtype_coe.comp measurable_subtype_coe)
    have hval : (fun P : M => (F P).val) = (fun P : M => P.val.map g) := funext hF
    rw [hval]
    exact hm.subtype_mk
  refine ⟨hFm, ?_⟩
  intro μ P hP A hA
  have heval : Measurable (fun Q : N => (Q.val : Measure Ξ) A) :=
    (Measure.measurable_coe hA).comp
      (measurable_subtype_coe.comp measurable_subtype_coe)
  refine ⟨heval, ?_⟩
  -- Pushforward commutes with each event evaluation in the barycentre identity.
  rw [ProbabilityMeasure.toMeasure_map, lintegral_map heval hFm]
  simp_rw [hF, ProbabilityMeasure.toMeasure_map, Measure.map_apply hg hA]
  exact (hP (g ⁻¹' A) (hA.preimage hg)).2

/-- Dynkin §§9.2 and 12.2: rational restriction is a measurable isomorphism of
stationary Markov laws and preserves arbitrary barycentres. Its inverse lifts
the time-zero marginal through the stationary state-law isomorphism. -/
theorem exists_realTime_rationalSkeleton_isomorphism_provider {E : Type*} [MeasurableSpace E]
    [StandardBorelSpace E] (p : ℝ≥0 → MarkovKernel E)
    (hp : IsMeasurableMarkovSemigroup p) :
    ∃ T : realTimeStationaryMarkovLaws p ≃ rationalTimeStationaryMarkovLaws p,
      IsConvexMeasurableIsomorphism (realTimeStationaryMarkovLaws p)
        (rationalTimeStationaryMarkovLaws p) T ∧
      ∀ P : realTimeStationaryMarkovLaws p, (T P).val = P.val.map rationalSkeleton := by
  -- Restriction preserves the ordered cylinders and rational shift stationarity.
  let F : realTimeStationaryMarkovLaws p → rationalTimeStationaryMarkovLaws p :=
    fun P => ⟨P.val.map rationalSkeleton, skeleton_mem p hp P⟩
  -- Upgrade the rational marginal by the bridge, and lift it to real time.
  obtain ⟨S, hS, hSlaw⟩ := exists_realTimeStationaryMarkov_isomorphism_provider p hp
  let G : rationalTimeStationaryMarkovLaws p → realTimeStationaryDistributions p :=
    fun Q => ⟨Q.val.map (processCoordinate 0), marginal_mem p hp Q⟩
  have hSzero (P : realTimeStationaryMarkovLaws p) :
      P.val.map (processCoordinate 0) = (S.symm P).val := by
    simpa only [Equiv.apply_symm_apply] using (hSlaw (S.symm P)).2 0
  have hleft (P : realTimeStationaryMarkovLaws p) : S (G (F P)) = P := by
    have hstate : G (F P) = S.symm P := by
      apply Subtype.ext
      change (P.val.map rationalSkeleton).map (processCoordinate 0) = _
      rw [skeleton_marginal]
      simpa only [Rat.cast_zero] using hSzero P
    rw [hstate, S.apply_symm_apply]
  have hright (Q : rationalTimeStationaryMarkovLaws p) : F (S (G Q)) = Q := by
    -- Both rational laws have the same marginal, hence the same cylinders.
    apply rational_eq_of_marginal_eq p
    change ((S (G Q)).val.map rationalSkeleton).map (processCoordinate 0) = _
    rw [skeleton_marginal]
    simpa only [Rat.cast_zero] using (hSlaw (G Q)).2 0
  let T : realTimeStationaryMarkovLaws p ≃ rationalTimeStationaryMarkovLaws p :=
    ⟨F, fun Q => S (G Q), hleft, hright⟩
  -- Restriction and the time-zero marginal preserve arbitrary barycentres by evaluation.
  have hforward : PreservesConvexStructure (realTimeStationaryMarkovLaws p)
      (rationalTimeStationaryMarkovLaws p) F :=
    preserves_of_map _ _ rationalSkeleton rationalSkeleton_measurable_provider F (fun _ => rfl)
  have hG : PreservesConvexStructure (rationalTimeStationaryMarkovLaws p)
      (realTimeStationaryDistributions p) G :=
    preserves_of_map _ _ (processCoordinate 0) (measurable_pi_apply 0) G (fun _ => rfl)
  have hbackward : PreservesConvexStructure (rationalTimeStationaryMarkovLaws p)
      (realTimeStationaryMarkovLaws p) T.symm := by
    refine ⟨hS.1.1.comp hG.1, ?_⟩
    intro μ Q hQ
    have hbary := hS.1.2 (μ.map G) (G Q) (hG.2 μ Q hQ)
    have hmap : (μ.map G).map S = μ.map (fun Q => S (G Q)) := by
      apply Subtype.ext
      exact Measure.map_map hS.1.1 hG.1
    rw [hmap] at hbary
    exact hbary
  exact ⟨T, ⟨hforward, hbackward⟩, fun _ => rfl⟩

end ExtremeDecomposition

end
