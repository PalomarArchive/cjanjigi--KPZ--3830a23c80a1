module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import ExtremeDecomposition.Frozen.RealTime.RegularPathMarkov.ContinuousMarkovPath

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace ExtremeDecomposition

def continuousPathShift {E : Type*} [TopologicalSpace E] (t : ℝ)
    (ω : ContinuousMarkovPath E) : ContinuousMarkovPath E :=
  ⟨fun s => ω (s + t), ω.continuous.comp (continuous_id.add continuous_const)⟩

end ExtremeDecomposition

end
