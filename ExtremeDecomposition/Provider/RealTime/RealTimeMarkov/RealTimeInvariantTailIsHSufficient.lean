module

public import ExtremeDecomposition.Provider.RealTime.RealTimeMarkov.RealTimeInvariantTailIsHSufficientAux
public import ExtremeDecomposition.Provider.RealTime.RealTimeMarkov.RationalTimeInvariantTailIsHSufficient
public import ExtremeDecomposition.Provider.RealTime.RealTimeMarkov.ExistsRealTimeRationalSkeletonIsomorphism
public import ExtremeDecomposition.Proofs.RationalStationaryClassClosure
public import ExtremeDecomposition.Proofs.RationalInvariantTailPullback
public import ExtremeDecomposition.Proofs.RealInvariantEventRationalRepresentative
public import Mathlib.Probability.Kernel.Integral

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

namespace ExtremeDecomposition

open RealTimeTailLift

/-- Dynkin Theorem 12.1, with the DY-A2 repair: lift the rational conditional
rows through the stationary-law isomorphism and condition on the common real
invariant past tail. This supplies the continuous-time skeleton argument left
implicit in Theorem 12.1, using the approved common-field repair. -/
theorem realTime_invariantTail_isHSufficient_provider {E : Type*} [MeasurableSpace E]
    [StandardBorelSpace E] (p : ℝ≥0 → MarkovKernel E)
    (hp : IsMeasurableMarkovSemigroup p) :
    IsHSufficient (realTimeStationaryMarkovLaws p) (realTimeInvariantTailField p) := by
  classical
  let M := realTimeStationaryMarkovLaws p
  let N := rationalTimeStationaryMarkovLaws p
  have hreal_le : realTimeInvariantTailField p ≤
      (inferInstance : MeasurableSpace (ℝ → E)) :=
    inf_le_right.trans (fun A hA => hA.1)
  by_cases hne : M.Nonempty
  swap
  · -- The empty class has no conditional identities or row obligations.
    refine ⟨⟨Kernel.id, inferInstance⟩, ⟨hreal_le, ?_⟩, ?_⟩
    · intro P hP
      exact (hne ⟨P, hP⟩).elim
    · intro P hP
      exact (hne ⟨P, hP⟩).elim
  obtain ⟨P₀, hP₀⟩ := hne
  obtain ⟨T, hT, hskel⟩ := exists_realTime_rationalSkeleton_isomorphism_provider p hp
  obtain ⟨Q, hQ, hrows⟩ := rationalTime_invariantTail_isHSufficient_provider p hp
  have hN : MeasurableSet N :=
    (rationalTimeStationaryMarkovLaws_convex_measurable p
      (rationalTimeTransitions_isMarkovTransitionFunction_provider p hp)).2
  -- Patch outside the measurable stationary rational class, then lift the same rows.
  let patch : ProbabilityMeasure (ℚ → E) → N := fun R =>
    if h : R ∈ N then ⟨R, h⟩ else T ⟨P₀, hP₀⟩
  have hpatch : Measurable patch := by
    apply Measurable.subtype_mk
    have heq : (fun R => (patch R).val) =
        (fun R => if R ∈ N then R else (T ⟨P₀, hP₀⟩).val) := by
      funext R
      dsimp only [patch]
      split_ifs <;> rfl
    change Measurable (fun R => (patch R).val)
    rw [heq]
    exact Measurable.ite hN measurable_id measurable_const
  let g : (ℚ → E) → N := fun ω => patch (kernelRow Q ω)
  have hg : Measurable g := hpatch.comp Q.val.measurable.subtype_mk
  have hgeq (R : N) : ∀ᵐ ω ∂(R.val : Measure _), (g ω).val = kernelRow Q ω := by
    filter_upwards [hrows R.val R.property] with ω hω
    dsimp only [g, patch]
    split_ifs with h
    · rfl
    · exact (h hω).elim
  let L : ProbabilityMeasure (ℚ → E) → ProbabilityMeasure (ℝ → E) :=
    fun R => (T.symm (patch R)).val
  have hL : Measurable L := measurable_subtype_coe.comp (hT.2.1.comp hpatch)
  let K : MarkovKernel (ℝ → E) :=
    ⟨⟨fun ω => (L (kernelRow Q (rationalSkeleton ω)) : Measure (ℝ → E)),
      measurable_subtype_coe.comp (hL.comp
        (Q.val.measurable.subtype_mk.comp rationalSkeleton_measurable_provider))⟩,
      ⟨fun ω => (L (kernelRow Q (rationalSkeleton ω))).property⟩⟩
  let : IsMarkovKernel K.val := K.property
  have hKrows : HasRowsInClass M K := by
    intro P _
    exact ae_of_all _ fun ω => (T.symm (patch (kernelRow Q (rationalSkeleton ω)))).property
  have hpull_le : (rationalTimeInvariantTailField E).comap rationalSkeleton ≤
      (inferInstance : MeasurableSpace (ℝ → E)) :=
    (MeasurableSpace.comap_mono hQ.1).trans rationalSkeleton_measurable_provider.comap_le
  -- The pullback field and the installed common field agree under each law.
  have hfields : AreMEquivalentFields M
      ((rationalTimeInvariantTailField E).comap rationalSkeleton)
      (realTimeInvariantTailField p) := by
    refine ⟨hpull_le, hreal_le, ?_⟩
    intro P hP
    constructor
    · intro A hA
      obtain ⟨B, hB, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hA
      have hC := (rationalInvariantTail_pullback_and_restrict p hp B hB).1
      exact ⟨_, hC, hpull_le _ ⟨B, hB, rfl⟩, hreal_le _ hC, EventuallyEq.rfl⟩
    · intro A hA
      obtain ⟨B, hB, heq⟩ :=
        realTime_aeInvariant_has_rationalInvariantTail_representative p ⟨P, hP⟩ A
          ⟨hA.2.1, hA.2.2 P hP⟩
      refine ⟨rationalSkeleton ⁻¹' B, ⟨B, hB, rfl⟩,
        hpull_le _ ⟨B, hB, rfl⟩, hreal_le _ hA, ?_⟩
      filter_upwards [heq] with ω hω
      simp only [Set.indicator_apply, mem_preimage, hω]
  have hcond : IsCommonConditionalKernel M
      ((rationalTimeInvariantTailField E).comap rationalSkeleton) K := by
    refine ⟨hpull_le, ?_⟩
    intro P hP A hA
    let P' : M := ⟨P, hP⟩
    have hind : Integrable (A.indicator (fun _ : (ℝ → E) => (1 : ℝ))) (P : Measure _) :=
      (integrable_const 1).indicator hA
    refine ⟨hind, ?_⟩
    -- Giry evaluations extend to every measurable test of the lifted row.
    let f : ProbabilityMeasure (ℚ → E) → ℝ := fun R => ((L R : Measure _) A).toReal
    have hf : Measurable f :=
      ((Measure.measurable_coe hA).comp (measurable_subtype_coe.comp hL)).ennreal_toReal
    have hv := row_test_has_version N (rationalTimeInvariantTailField E) Q hQ (T P') f hf
    have hversion : AEStronglyMeasurable[(rationalTimeInvariantTailField E).comap rationalSkeleton]
        (fun ω => (K.val ω A).toReal) (P : Measure _) := by
      refine ⟨fun ω => hv.mk (fun x => f (kernelRow Q x)) (rationalSkeleton ω),
        hv.stronglyMeasurable_mk.comp_measurable (comap_measurable _), ?_⟩
      have heq : (fun x => f (kernelRow Q x)) =ᵐ[(P : Measure _).map rationalSkeleton]
          hv.mk (fun x => f (kernelRow Q x)) := by
        simpa only [hskel P', ProbabilityMeasure.toMeasure_map] using hv.ae_eq_mk
      exact ae_of_ae_map rationalSkeleton_measurable_provider.aemeasurable heq
    have hKint : Integrable (fun ω => (K.val ω A).toReal) (P : Measure _) := by
      simpa only [Measure.real] using
        (Kernel.IsMarkovKernel.integrable (P : Measure (ℝ → E)) K.val hA)
    -- On each positive normalized restriction the same row law has that law as barycentre.
    have htest (B : Set (ℚ → E)) (hB : MeasurableSet[rationalTimeInvariantTailField E] B) :
        ∫⁻ ω in rationalSkeleton ⁻¹' B, K.val ω A ∂(P : Measure _) =
          (P : Measure _) (A ∩ (rationalSkeleton ⁻¹' B)) := by
      let C := rationalSkeleton (E := E) ⁻¹' B
      by_cases hz : (P : Measure _) C = 0
      · have hr : (P : Measure _).restrict C = 0 := Measure.restrict_eq_zero.mpr hz
        have hi : (P : Measure _) (A ∩ C) = 0 := measure_mono_null inter_subset_right hz
        change ∫⁻ ω, K.val ω A ∂((P : Measure _).restrict C) = _
        rw [hr, lintegral_zero_measure, hi]
      · obtain ⟨R, hR⟩ := (rationalInvariantTail_pullback_and_restrict p hp B hB).2 P' hz
        have hbary := patched_row_barycentre N (rationalTimeInvariantTailField E)
          Q hQ hrows (T R) g hg (hgeq (T R))
        have hlift := hT.2.2 ((T R).val.map g) (T R) hbary
        rw [T.symm_apply_apply] at hlift
        have hmix := (hlift A hA).2
        have hEval : Measurable (fun S : M => (S.val : Measure (ℝ → E)) A) :=
          (Measure.measurable_coe hA).comp
            (measurable_subtype_coe.comp measurable_subtype_coe)
        rw [ProbabilityMeasure.toMeasure_map, lintegral_map hEval hT.2.1,
          ProbabilityMeasure.toMeasure_map,
          lintegral_map (show Measurable (fun S : N => ((T.symm S).val : Measure _) A)
            from hEval.comp hT.2.1) hg, hskel R,
          ProbabilityMeasure.toMeasure_map,
          lintegral_map (show Measurable (fun ω => ((T.symm (g ω)).val : Measure _) A)
            from (hEval.comp hT.2.1).comp hg)
            rationalSkeleton_measurable_provider] at hmix
        change (R.val : Measure _) A = ∫⁻ ω, K.val ω A ∂(R.val : Measure _) at hmix
        rw [hR, Measure.smul_apply, Measure.restrict_apply hA,
          lintegral_smul_measure] at hmix
        have hc := congrArg (fun z : ℝ≥0∞ => (P : Measure _) C * z) hmix
        change (P : Measure _) C * (((P : Measure _) C)⁻¹ * (P : Measure _) (A ∩ C)) =
          (P : Measure _) C * (((P : Measure _) C)⁻¹ *
            ∫⁻ ω in C, K.val ω A ∂(P : Measure _)) at hc
        simpa only [smul_eq_mul, ← mul_assoc,
          ENNReal.mul_inv_cancel hz (measure_ne_top _ _), one_mul] using hc.symm
    -- Undo normalization, then use the defining integrals of conditional expectation.
    have hce : (fun ω => (K.val ω A).toReal) =ᵐ[(P : Measure _)]
        (P : Measure _)[A.indicator (fun _ : (ℝ → E) => (1 : ℝ)) |
          (rationalTimeInvariantTailField E).comap rationalSkeleton] := by
      apply ae_eq_condExp_of_forall_setIntegral_eq hpull_le hind
        (fun _ _ _ => hKint.integrableOn) _ hversion
      intro C hC _
      obtain ⟨B, hB, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hC
      rw [integral_toReal (K.val.measurable_coe hA).aemeasurable
          (ae_of_all _ fun ω => measure_lt_top (K.val ω) A), htest B hB]
      rw [integral_indicator hA, Measure.restrict_restrict hA,
        integral_const, Measure.real, Measure.restrict_apply_univ, smul_eq_mul, mul_one]
    exact hce.symm
  -- Field equivalence transfers the lifted kernel without changing any row.
  exact ⟨K, commonConditionalKernel_of_equivalentField M _ _ K hcond hfields, hKrows⟩

end ExtremeDecomposition

end
