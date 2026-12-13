module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.MeasureTheory.Measure.RegularityCompacts

/-! Compact supports contained in a prescribed set of full probability. -/

@[expose] public section

namespace PathLaws

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

/-- The compact support used in the Baire argument for `syn=>uniq` stays inside the basin. -/
theorem exists_compact_support_in_basin
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [PolishSpace X]
    (P : ProbabilityMeasure X) (C₀ : Set X) (hC₀ : MeasurableSet C₀)
    (hPC₀ : (P : Measure X) C₀ = 1) :
    ∃ K : Set X, K ⊆ C₀ ∧ IsCompact K ∧ K.Nonempty ∧
      ∀ U : Set X, IsOpen U → (K ∩ U).Nonempty → 0 < (P : Measure X) (K ∩ U) := by
  -- Inner regularity gives a compact set of positive mass within the common basin.
  obtain ⟨K₀, hK₀C, ⟨hK₀, hK₀closed⟩, hK₀pos⟩ :=
    innerRegular_isCompact_isClosed_measurableSet_of_finite (P : Measure X)
      hC₀ 0 (show 0 < (P : Measure X) C₀ by rw [hPC₀]; exact zero_lt_one)
  let μ := (P : Measure X).restrict K₀
  have hμne : μ ≠ 0 := by
    intro hz
    have : μ univ = 0 := by rw [hz]; rfl
    rw [Measure.restrict_apply_univ] at this
    exact hK₀pos.ne' this
  have hsub : μ.support ⊆ K₀ := by
    intro x hx
    have := (Measure.support_restrict_subset (μ := (P : Measure X)) (s := K₀)) hx
    exact hK₀closed.closure_eq ▸ this.1
  refine ⟨μ.support, hsub.trans hK₀C, hK₀.of_isClosed_subset μ.isClosed_support hsub,
    Measure.nonempty_support hμne, ?_⟩
  -- Restricting to the support removes a null set and leaves every relative open set positive.
  intro U hU ⟨x, hxK, hxU⟩
  have hpos : 0 < μ U :=
    (Measure.mem_support_iff_forall x).mp hxK U (hU.mem_nhds hxU)
  have hle : μ U ≤ (P : Measure X) (μ.support ∩ U) := by
    rw [← measure_inter_conull (s := U) (Measure.measure_compl_support (μ := μ)),
      inter_comm U μ.support]
    exact Measure.restrict_le_self _
  exact hpos.trans_le hle

end PathLaws

end
