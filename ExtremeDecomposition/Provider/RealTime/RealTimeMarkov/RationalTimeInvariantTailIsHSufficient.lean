module

public import ExtremeDecomposition.Frozen.Core.Sufficiency.IsHSufficient
public import ExtremeDecomposition.Proofs.RationalCyclicTailSufficiency
public import ExtremeDecomposition.Proofs.RationalCyclicInvariantFields
public import ExtremeDecomposition.Proofs.RationalStationaryInvariantFamily
public import ExtremeDecomposition.Provider.RealTime.RealTimeMarkov.RationalTimeTransitionsIsMarkovTransitionFunction
public import ExtremeDecomposition.Provider.Limits.AsymptoticSufficiency.ExistsSufficientKernelOfConditionalLimits
public import ExtremeDecomposition.Provider.Core.KernelInvariance.SufficientStatisticForIffCommonConditionalKernel
public import ExtremeDecomposition.Provider.Core.KernelInvariance.InvariantFieldPreservesConditionalExpectations
public import ExtremeDecomposition.Provider.Shift.Shift.ShiftKernelActsOnFunction
public import ExtremeDecomposition.Proofs.ConditionalInvariantRows
public import ExtremeDecomposition.Proofs.AveragingInvariantFieldAux
public import ExtremeDecomposition.Provider.ReverseMartingale.TendstoAeCondExpOfAntitone

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology ProbabilityTheory

namespace ExtremeDecomposition

/-- Dynkin Theorem 12.1 on the rational skeleton: reverse convergence through
factorial-step cyclic invariant tails gives one conditional kernel whose rows
are stationary Markov laws under every rational shift. -/
theorem rationalTime_invariantTail_isHSufficient_provider {E : Type*} [MeasurableSpace E]
    [StandardBorelSpace E] (p : ℝ≥0 → MarkovKernel E)
    (hp : IsMeasurableMarkovSemigroup p) :
    IsHSufficient (rationalTimeStationaryMarkovLaws p) (rationalTimeInvariantTailField E) := by
  classical
  have htransition := rationalTimeTransitions_isMarkovTransitionFunction_provider p hp
  obtain ⟨spec, hθ, hfields, hclass⟩ :=
    exists_rational_stationary_invariant_family p htransition
  let F : ℕ → MeasurableSpace (ℚ → E) := fun n =>
    @MeasurableSpace.invariants _ (rationalTimeTailField E)
      (rationalTimeShift ((Nat.factorial n : ℚ)⁻¹))
  have hF : Antitone F ∧ (⨅ n, F n) = rationalTimeInvariantTailField E :=
    rationalTime_cyclicInvariantFields
  have htail_le : rationalTimeTailField E ≤ (inferInstance : MeasurableSpace (ℚ → E)) :=
    (iInf_le _ (0 : ℚ)).trans
      ((hfields 0).symm ▸ spec.field_le (OrderDual.toDual 0))
  have hF_le (n : ℕ) : F n ≤ (inferInstance : MeasurableSpace (ℚ → E)) :=
    (@MeasurableSpace.invariants_le _ (rationalTimeTailField E) _).trans htail_le
  have hfield : rationalTimeInvariantTailField E ≤
      (inferInstance : MeasurableSpace (ℚ → E)) :=
    (iInf_le _ (0 : ℚ)).trans ((@MeasurableSpace.invariants_le _ (rationalTimeTailField E) _).trans htail_le)
  -- The single-shift corollary supplies common conditional kernels for every cyclic field.
  have hcyclic (n : ℕ) : ∃ Q : MarkovKernel (ℚ → E),
      IsCommonConditionalKernel (rationalTimeStationaryMarkovLaws p) (F n) Q := by
    obtain ⟨Q, _, _, hQ⟩ :=
      exists_rationalTime_cyclicInvariantTail_commonConditionalKernel p htransition n
    exact ⟨Q, hQ⟩
  choose Qn hQn using hcyclic
  have hstat (n : ℕ) :
      IsSufficientStatisticFor (rationalTimeStationaryMarkovLaws p) (F n) (Qn n) :=
    (sufficientStatisticFor_iff_commonConditionalKernel_provider _ _ _).2 (hQn n)
  -- Reverse martingale convergence identifies the limit on the literal field intersection.
  have hlim : ∀ f : (ℚ → E) → ℝ,
      IsBoundedMeasurable (inferInstance : MeasurableSpace (ℚ → E)) f →
      HasConditionalKernelLimit (rationalTimeStationaryMarkovLaws p)
        (rationalTimeInvariantTailField E) Qn f := by
    intro f hf
    refine ⟨hfield, hf.1, ?_⟩
    intro P hP
    have hfint : Integrable f (P : Measure (ℚ → E)) := hf.integrable _
    have hlocal (n : ℕ) : (P : Measure (ℚ → E))[f | F n] =ᵐ[(P : Measure (ℚ → E))]
        (fun ω => ∫ x, f x ∂((Qn n).val ω)) := by
      obtain ⟨Pf, hPf, hce⟩ := (hstat n).2 f hf
      filter_upwards [(hce P hP).2] with ω hω
      exact hω.trans (hPf ω).2
    have hreverse := tendsto_ae_condExp_of_antitone_provider
      (P : Measure (ℚ → E)) F hF.1 hF_le f hfint
    rw [hF.2] at hreverse
    refine ⟨hfint, ?_⟩
    filter_upwards [ae_all_iff.2 hlocal, hreverse] with ω hlocalω hreverseω
    refine ⟨?_, hreverseω.congr (fun n => hlocalω n)⟩
    intro n
    let : IsMarkovKernel (Qn n).val := (Qn n).property
    exact hf.integrable _
  -- Lemma 4.1 reconstructs a single sufficient kernel from those conditional limits.
  have hpath : IsBSpace (ℚ → E) := processPath_isBSpace_provider (fun _ : ℚ => E)
  obtain ⟨Q, hQstat, _⟩ := exists_sufficient_kernel_of_conditional_limits_provider
    (rationalTimeStationaryMarkovLaws p) (rationalTimeInvariantTailField E)
    Qn hpath hfield hlim
  have htail_field (q : ℚ) : rationalTimeInvariantTailField E ≤
      spec.field (OrderDual.toDual q) := by
    rw [hfields q]
    exact (iInf_le _ (0 : ℚ)).trans
      ((@MeasurableSpace.invariants_le _ (rationalTimeTailField E) _).trans (iInf_le _ q))
  -- The Gibbs equation and the tower through each past field give (3.19) for the specification.
  have hpres_spec (P : ProbabilityMeasure (ℚ → E))
      (hP : P ∈ rationalTimeStationaryMarkovLaws p) (q : ℚ) :
      PreservesConditionalExpectations (rationalTimeInvariantTailField E) P
        (spec.kernel (OrderDual.toDual q)) := by
    have hfamily := hclass ▸ hP
    have hGibbs : IsGibbsState spec P :=
      (isGibbsState_iff_forall_isInvariantMeasure_provider spec P).2
        (fun r => hfamily (Sum.inl (OrderDual.ofDual r)))
    refine ⟨hfield, ?_⟩
    intro f hf
    obtain ⟨Pf, hPf, hfint, hce⟩ := hGibbs f hf (OrderDual.toDual q)
    have hPfint : Integrable Pf (P : Measure (ℚ → E)) := integrable_condExp.congr hce
    refine ⟨Pf, hPf, hfint, hPfint, ?_⟩
    exact (condExp_condExp_of_le (htail_field q)
      (spec.field_le (OrderDual.toDual q))).symm.trans (condExp_congr_ae hce)
  -- Literal rational invariance fixes event indicators, so Lemma 3.1 applies to every shift.
  have hpres_shift (P : ProbabilityMeasure (ℚ → E))
      (hP : P ∈ rationalTimeStationaryMarkovLaws p) (q : ℚ) :
      PreservesConditionalExpectations (rationalTimeInvariantTailField E) P
        (shiftKernel (rationalTimeShift q) (hθ q)) := by
    apply invariantField_preservesConditionalExpectations_provider _ _ hfield
      ?_ P ((hclass ▸ hP) (Sum.inr q))
    intro A hA
    have hAq := MeasurableSpace.measurableSet_iInf.mp hA q
    have hAm := hfield A hA
    have hf : IsBoundedMeasurable (inferInstance : MeasurableSpace (ℚ → E))
        (A.indicator (fun _ : ℚ → E => (1 : ℝ))) := by
      refine ⟨measurable_const.indicator hAm, 1, fun ω => ?_⟩
      by_cases hω : ω ∈ A
      · simp only [Set.indicator_of_mem hω, abs_one, le_refl]
      · simp only [Set.indicator_of_notMem hω, abs_zero, zero_le_one]
    have hfixed : (A.indicator (fun _ : ℚ → E => (1 : ℝ))) ∘ rationalTimeShift q =
        A.indicator (fun _ : ℚ → E => (1 : ℝ)) :=
      by
      let : MeasurableSpace (ℚ → E) := rationalTimeTailField E
      exact MeasurableSpace.comp_eq_of_measurable_invariants
        (measurable_const.indicator hAq)
    have haction := shiftKernel_actsOnFunction_provider _ (hθ q) _ hf
    rw [hfixed] at haction
    exact ⟨hAm, haction⟩
  -- Apply (3.23) to this same Q and intersect over the countable specification-and-shift family.
  have hrows : HasRowsInClass (rationalTimeStationaryMarkovLaws p) Q := by
    intro P hP
    have hpres (i : ℚ ⊕ ℚ) :
        PreservesConditionalExpectations (rationalTimeInvariantTailField E) P
          (Sum.elim (fun q => spec.kernel (OrderDual.toDual q))
            (fun q => shiftKernel (rationalTimeShift q) (hθ q)) i) := by
      cases i with
      | inl q => exact hpres_spec P hP q
      | inr q => exact hpres_shift P hP q
    have hall := ae_all_iff.2 (fun i : ℚ ⊕ ℚ =>
      ae_invariant_rows_of_preservesConditionalExpectations
        (rationalTimeStationaryMarkovLaws p) (rationalTimeInvariantTailField E) Q _
        hQstat P hP (hpres i))
    filter_upwards [hall] with ω hω
    rw [hclass]
    exact hω
  exact ⟨Q, (sufficientStatisticFor_iff_commonConditionalKernel_provider _ _ Q).1 hQstat,
    hrows⟩

end ExtremeDecomposition

end
