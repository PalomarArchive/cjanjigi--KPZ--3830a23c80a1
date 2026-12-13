module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import ExtremeDecomposition.Frozen.Core.KernelInvariance.KernelActsOnMeasure
public import ExtremeDecomposition.Frozen.Shift.Shift.ShiftKernel

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal

namespace ExtremeDecomposition

/-- The shift sends a probability to its pushforward, evaluated by inverse images
of measurable events (Dynkin §6.1). -/
theorem shiftKernel_actsOnMeasure_provider {Ω : Type*} [MeasurableSpace Ω]
    (T : Ω → Ω) (hT : Measurable T) (P : ProbabilityMeasure Ω) :
    KernelActsOnMeasure (shiftKernel T hT) P (P.map T) ∧
      ∀ A : Set Ω, MeasurableSet A →
        (P.map T : Measure Ω) A = (P : Measure Ω) (T ⁻¹' A) := by
  -- Pushforward evaluation gives the inverse-image formula.
  have hmap (A : Set Ω) (hA : MeasurableSet A) :
      (P.map T : Measure Ω) A = (P : Measure Ω) (T ⁻¹' A) :=
    P.map_apply' hT.aemeasurable hA
  refine ⟨?_, hmap⟩
  intro A hA
  -- Each deterministic row evaluates as the indicator of the inverse image.
  have hrow (ω : Ω) : (shiftKernel T hT).val ω A =
      (T ⁻¹' A).indicator (fun _ => (1 : ℝ≥0∞)) ω := by
    simp only [shiftKernel, Kernel.deterministic_apply, Measure.dirac_apply' _ hA,
      Set.indicator, Set.mem_preimage]
    rfl
  refine ⟨(shiftKernel T hT).val.measurable_coe hA, ?_⟩
  -- Integrating that indicator recovers its probability.
  rw [hmap A hA]
  simp_rw [hrow]
  exact (lintegral_indicator_one (hT hA)).symm

end ExtremeDecomposition

end
