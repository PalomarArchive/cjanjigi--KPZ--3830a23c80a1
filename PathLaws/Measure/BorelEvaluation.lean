module

public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

@[expose] public section

open MeasureTheory

namespace PathLaws

/-- A continuous family of probability measures has measurable evaluations on Borel sets.
This is the Portmanteau and π–λ argument used for `eq:m2mdef`. -/
theorem measurable_probabilityMeasure_apply_of_continuous
    {E Y : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
    [MetricSpace Y] [TopologicalSpace.SeparableSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (Q : E → ProbabilityMeasure Y) (hQ : Continuous Q) :
    ∀ A : Set Y, MeasurableSet A → Measurable (fun p => (Q p).toMeasure A) := by
  -- Portmanteau makes evaluation on each open set lower semicontinuous.
  have hopen : ∀ A : Set Y, IsOpen A → Measurable (fun p => (Q p).toMeasure A) := by
    intro A hA
    have hlower : LowerSemicontinuous (fun p => (Q p).toMeasure A) := by
      apply lowerSemicontinuous_iff_le_liminf.mpr
      intro p
      exact ProbabilityMeasure.le_liminf_measure_open_of_tendsto hQ.continuousAt hA
    exact hlower.measurable
  -- The open π-system generates the Borel sets, so the π–λ theorem applies.
  have hmeasure : Measurable (fun p => (Q p).toMeasure) :=
    Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
      BorelSpace.measurable_eq isPiSystem_isOpen hopen
  intro A hA
  exact (Measure.measurable_coe hA).comp hmeasure

end PathLaws
