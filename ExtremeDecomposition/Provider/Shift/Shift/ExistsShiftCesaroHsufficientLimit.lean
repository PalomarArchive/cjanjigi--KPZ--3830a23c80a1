module

public import Mathlib.MeasureTheory.MeasurableSpace.Invariants
public import ErgodicTheory.Endomorphism.Pointwise
public import ExtremeDecomposition.Frozen.Core.Sufficiency.HasRowsInClass
public import ExtremeDecomposition.Frozen.Core.KernelInvariance.InvariantMeasures
public import ExtremeDecomposition.Frozen.Shift.Shift.ShiftCesaroKernels
public import ExtremeDecomposition.Provider.Shift.Shift.IsInvariantMeasureShiftKernelIffMeasurePreserving
public import ExtremeDecomposition.Provider.Shift.Shift.ShiftCesaroKernelActsOnFunction
public import ExtremeDecomposition.Provider.Limits.AsymptoticSufficiency.ExistsSufficientKernelOfConditionalLimits
public import ExtremeDecomposition.Provider.Limits.SupportSystem.IsBSpaceCountablyGenerated
public import ExtremeDecomposition.Provider.Core.KernelInvariance.InvariantFieldPreservesConditionalExpectations
public import ExtremeDecomposition.Provider.Core.KernelInvariance.SufficientStatisticForIffCommonConditionalKernel
public import ExtremeDecomposition.Proofs.ConditionalInvariantRows

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal

namespace ExtremeDecomposition

/-- Dynkin Lemma 6.1: the shift Cesàro kernels converge to a common conditional
kernel on the invariant field, whose rows are invariant almost surely. -/
theorem exists_shift_cesaro_hsufficient_limit_provider {Ω : Type*} [MeasurableSpace Ω]
    (hΩ : IsBSpace Ω) (T : Ω → Ω) (hT : Measurable T) :
    ∃ Q : MarkovKernel Ω,
      IsSufficientStatisticFor (invariantMeasures (shiftKernel T hT))
        (MeasurableSpace.invariants T) Q ∧
      IsCommonConditionalKernel (invariantMeasures (shiftKernel T hT))
        (MeasurableSpace.invariants T) Q ∧
      HasRowsInClass (invariantMeasures (shiftKernel T hT)) Q ∧
      TendstoKernelMAE (invariantMeasures (shiftKernel T hT)) (shiftCesaroKernels T hT) Q := by
  have hfield := MeasurableSpace.invariants_le T
  -- Birkhoff and the action formula (6.1) give the conditional limits (4.2).
  have hlim : ∀ f : Ω → ℝ, IsBoundedMeasurable (inferInstance : MeasurableSpace Ω) f →
      HasConditionalKernelLimit (invariantMeasures (shiftKernel T hT))
        (MeasurableSpace.invariants T) (shiftCesaroKernels T hT) f := by
    intro f hf
    refine ⟨hfield, hf.1, ?_⟩
    intro P hP
    obtain ⟨C, hC⟩ := hf.2
    have hfint : Integrable f (P : Measure Ω) :=
      Integrable.of_bound hf.1.stronglyMeasurable.aestronglyMeasurable C
        (ae_of_all _ fun x => (Real.norm_eq_abs (f x)).symm ▸ hC x)
    have hmp : MeasurePreserving T (P : Measure Ω) (P : Measure Ω) :=
      (isInvariantMeasure_shiftKernel_iff_measurePreserving_provider T hT P).1 hP
    have hbirkhoff := ErgodicTheory.tendsto_cesaro_of_measurePreserving
      (P : Measure Ω) T hmp f hfint
    have haction (n : ℕ) := shiftCesaroKernel_actsOnFunction_provider
      T hT ⟨n + 1, Nat.succ_pos n⟩ f hf
    refine ⟨hfint, ?_⟩
    filter_upwards [hbirkhoff] with ω hω
    refine ⟨fun n => (haction n ω).1, ?_⟩
    exact hω.congr fun n => (haction n ω).2
  -- Lemma 4.1 reconstructs one kernel, retaining its convergence evidence.
  obtain ⟨Q, hQstat, hQlim⟩ := exists_sufficient_kernel_of_conditional_limits_provider
    (invariantMeasures (shiftKernel T hT)) (MeasurableSpace.invariants T)
    (shiftCesaroKernels T hT) hΩ hfield hlim
  have hQcond : IsCommonConditionalKernel (invariantMeasures (shiftKernel T hT))
      (MeasurableSpace.invariants T) Q :=
    (sufficientStatisticFor_iff_commonConditionalKernel_provider _ _ Q).1 hQstat
  -- Literal invariant events have fixed indicators under the deterministic shift.
  have hinv : ∀ A : Set Ω, MeasurableSet[MeasurableSpace.invariants T] A →
      IsQInvariant (shiftKernel T hT) A := by
    intro A hA
    have hAm := (MeasurableSpace.measurableSet_invariants.mp hA).1
    have hf : IsBoundedMeasurable (inferInstance : MeasurableSpace Ω)
        (A.indicator (fun _ : Ω => (1 : ℝ))) := by
      refine ⟨measurable_const.indicator hAm, 1, fun x => ?_⟩
      by_cases hx : x ∈ A <;> simp [hx]
    have hfixed : (A.indicator (fun _ : Ω => (1 : ℝ))) ∘ T =
        A.indicator (fun _ : Ω => (1 : ℝ)) := by
      exact MeasurableSpace.comp_eq_of_measurable_invariants
        (measurable_const.indicator hA)
    have haction := shiftKernel_actsOnFunction_provider T hT _ hf
    rw [hfixed] at haction
    exact ⟨hAm, haction⟩
  -- Lemma 3.1, (3.19), followed by (3.23), makes this same kernel's rows invariant.
  let : MeasurableSpace.CountablyGenerated Ω := hΩ.countablyGenerated_provider
  have hrows : HasRowsInClass (invariantMeasures (shiftKernel T hT)) Q := by
    intro P hP
    have hpres := invariantField_preservesConditionalExpectations_provider
      (shiftKernel T hT) (MeasurableSpace.invariants T) hfield hinv P hP
    exact ae_invariant_rows_of_preservesConditionalExpectations
      (invariantMeasures (shiftKernel T hT)) (MeasurableSpace.invariants T)
      Q (shiftKernel T hT) hQstat P hP hpres
  exact ⟨Q, hQstat, hQcond, hrows, hQlim⟩

end ExtremeDecomposition

end
