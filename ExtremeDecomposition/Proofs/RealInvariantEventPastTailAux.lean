module

public import ExtremeDecomposition.Frozen.RealTime.RealTimeMarkov.RealTimeTailField
public import ExtremeDecomposition.Frozen.RealTime.RealTimeMarkov.RealTimeShift
public import Mathlib.MeasureTheory.Constructions.Cylinders
public import Mathlib.MeasureTheory.Measure.SeparableMeasure

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology symmDiff

namespace ExtremeDecomposition

/-- Dynkin Theorem 12.1, DY-A2: finite-coordinate events approximate every measurable
path event under a probability law. -/
theorem exists_cylinder_symmDiff_lt {E : Type*} [MeasurableSpace E]
    (P : ProbabilityMeasure (ℝ → E)) (A : Set (ℝ → E)) (hA : MeasurableSet A)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (s : Finset ℝ) (C : Set (∀ _ : s, E)), MeasurableSet C ∧
      (P : Measure (ℝ → E)) (A ∆ cylinder s C) < ENNReal.ofReal ε := by
  -- The finite cylinders form a generating algebra of the product field.
  have halg : IsSetAlgebra (measurableCylinders (fun _ : ℝ => E)) :=
    ⟨empty_mem_measurableCylinders _, fun _ h => compl_mem_measurableCylinders h,
      fun _ _ h k => union_mem_measurableCylinders h k⟩
  have hdense := Measure.MeasureDense.of_generateFrom_isSetAlgebra_finite
    (P : Measure (ℝ → E)) halg generateFrom_measurableCylinders.symm
  -- Apply finite-measure approximation and unpack the finite support.
  obtain ⟨D, hD, herr⟩ := hdense.approx A hA (measure_ne_top _ _) ε hε
  obtain ⟨s, C, hC, rfl⟩ := (mem_measurableCylinders D).mp hD
  exact ⟨s, C, hC, herr⟩

/-- Dynkin Theorem 12.1, DY-A2: translating a finite-coordinate event far enough
into the past makes it measurable before any prescribed cutoff. -/
theorem exists_shift_cylinder_measurable_past {E : Type*} [MeasurableSpace E]
    (s : Finset ℝ) (C : Set (∀ _ : s, E)) (hC : MeasurableSet C) (r : ℝ) :
    ∃ t : ℝ, MeasurableSet[pastLE (fun _ : ℝ => E) r]
      (realTimeShift t ⁻¹' cylinder s C) := by
  classical
  -- A finite support has a common upper bound, including when it is empty.
  obtain ⟨b, hb⟩ := s.finite_toSet.bddAbove
  refine ⟨r - b, ?_⟩
  let : MeasurableSpace (ℝ → E) := pastLE (fun _ : ℝ => E) r
  -- Each translated coordinate is a generator of the prescribed past field.
  have hcoord (u : s) : @Measurable (ℝ → E) E
      (pastLE (fun _ : ℝ => E) r) inferInstance (fun ω => ω (u.val + (r - b))) := by
    have hu : u.val + (r - b) ≤ r := by
      have := hb u.property
      linarith
    exact (measurable_iff_comap_le.mpr (le_iSup_of_le
      (⟨u.val + (r - b), hu⟩ : Set.Iic r) le_rfl))
  exact hC.preimage (Measurable.of_eval hcoord)

end ExtremeDecomposition

end
