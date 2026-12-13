module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.CompactOpen
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

@[expose] public section

namespace GreensCDRP

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

def StochLE {s t : ℝ} (P Q : Measure C(↥(Set.Icc s t), ℝ)) : Prop :=
  IsProbabilityMeasure P ∧ IsProbabilityMeasure Q ∧
  ∀ F : C(C(↥(Set.Icc s t), ℝ), ℝ), (∃ C : ℝ, ∀ X, |F X| ≤ C) →
    (∀ X Y : C(↥(Set.Icc s t), ℝ), (∀ u, X u ≤ Y u) → F X ≤ F Y) →
    Integrable F P ∧ Integrable F Q ∧ ∫ X, F X ∂P ≤ ∫ X, F X ∂Q

end GreensCDRP

end
