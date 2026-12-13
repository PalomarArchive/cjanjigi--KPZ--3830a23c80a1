module

public import ExtremeDecomposition.Provider.Shift.Shift.ExistsShiftCesaroHsufficientLimit
public import ExtremeDecomposition.Frozen.Limits.AsymptoticSufficiency.IsAsymptoticallyHSufficient
public import ExtremeDecomposition.Frozen.Core.Sufficiency.IsHSufficient

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal

namespace ExtremeDecomposition

/-- Dynkin Lemma 6.1: the shift Cesàro kernels are asymptotically H-sufficient,
and the invariant field is H-sufficient for the invariant measures. -/
theorem shift_cesaro_isAsymptoticallyHSufficient_provider {Ω : Type*} [MeasurableSpace Ω]
    (hΩ : IsBSpace Ω) (T : Ω → Ω) (hT : Measurable T) :
    IsAsymptoticallyHSufficient (invariantMeasures (shiftKernel T hT))
      (shiftCesaroKernels T hT) ∧
      IsHSufficient (invariantMeasures (shiftKernel T hT)) (MeasurableSpace.invariants T) := by
  -- Lemma 6.1 supplies one conditional limit kernel with invariant rows.
  obtain ⟨Q, hstat, hcond, hrows, hlim⟩ :=
    exists_shift_cesaro_hsufficient_limit_provider hΩ T hT
  -- Package that same kernel as the limiting H-sufficient statistic.
  have hasymptotic : IsAsymptoticallyHSufficient (invariantMeasures (shiftKernel T hT))
      (shiftCesaroKernels T hT) :=
    ⟨Q, ⟨⟨MeasurableSpace.invariants T, hstat⟩, hrows⟩, hlim⟩
  -- Its conditional-kernel property gives H-sufficiency of the invariant field.
  have hfield : IsHSufficient (invariantMeasures (shiftKernel T hT))
      (MeasurableSpace.invariants T) := ⟨Q, hcond, hrows⟩
  exact ⟨hasymptotic, hfield⟩

end ExtremeDecomposition

end
