module

public import ExtremeDecomposition.Frozen.Core.Sufficiency.IsBoundedMeasurable
public import ExtremeDecomposition.Frozen.Core.KernelInvariance.KernelActsOnFunction
public import ExtremeDecomposition.Frozen.Shift.Shift.ShiftKernel

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal

namespace ExtremeDecomposition

/-- Dynkin §6.1: the deterministic shift acts on a bounded measurable function by composition. -/
theorem shiftKernel_actsOnFunction_provider {Ω : Type*} [m : MeasurableSpace Ω]
    (T : Ω → Ω) (hT : Measurable T) (f : Ω → ℝ) (hf : IsBoundedMeasurable m f) :
    KernelActsOnFunction (shiftKernel T hT) f (f ∘ T) := by
  intro ω
  -- The shift row is the point mass at the transformed point.
  have hrow : (shiftKernel T hT).val ω = Measure.dirac (T ω) :=
    Kernel.deterministic_apply hT ω
  -- Measurability makes the real test integrable against this point mass.
  have hint : Integrable f (Measure.dirac (T ω)) :=
    integrable_dirac' hf.1.stronglyMeasurable (by simp only [enorm_lt_top])
  -- Evaluating the Dirac integral gives Dynkin's composition formula.
  have heval : (∫ x, f x ∂(Measure.dirac (T ω))) = f (T ω) :=
    integral_dirac' f (T ω) hf.1.stronglyMeasurable
  rw [hrow]
  exact ⟨hint, heval.symm⟩

end ExtremeDecomposition

end
