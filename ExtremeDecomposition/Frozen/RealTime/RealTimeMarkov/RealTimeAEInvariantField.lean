module

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Invariants
public import Mathlib.Analysis.Convex.Extreme
public import ExtremeDecomposition.Frozen.RealTime.RealTimeMarkov.RealTimeStationaryMarkovLaws

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal

namespace ExtremeDecomposition

@[instance_reducible]
def realTimeAEInvariantField {E : Type*} [MeasurableSpace E]
    (p : ℝ≥0 → MarkovKernel E) :
    MeasurableSpace (ProcessPath (fun _ : ℝ => E)) where
  MeasurableSet' A := MeasurableSet A ∧ ∀ P ∈ realTimeStationaryMarkovLaws p,
    ∀ t : ℝ, ∀ᵐ ω ∂(P : Measure _), ω ∈ A ↔ realTimeShift t ω ∈ A
  measurableSet_empty := ⟨MeasurableSet.empty, by intros; simp⟩
  measurableSet_compl := by
    intro A hA
    refine ⟨hA.1.compl, ?_⟩
    intro P hP t
    filter_upwards [hA.2 P hP t] with ω hω
    exact not_congr hω
  measurableSet_iUnion := by
    intro A hA
    refine ⟨MeasurableSet.iUnion (fun n => (hA n).1), ?_⟩
    intro P hP t
    have hall : ∀ᵐ ω ∂(P : Measure _),
        ∀ n : ℕ, ω ∈ A n ↔ realTimeShift t ω ∈ A n :=
      ae_all_iff.mpr (fun n => (hA n).2 P hP t)
    filter_upwards [hall] with ω hω
    simpa only [Set.mem_iUnion] using (exists_congr hω)

end ExtremeDecomposition

end
