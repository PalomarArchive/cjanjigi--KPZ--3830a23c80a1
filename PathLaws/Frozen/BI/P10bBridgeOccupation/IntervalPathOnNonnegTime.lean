module

public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.Instances.NNReal.Lemmas

@[expose] public section

universe u

namespace PathLaws

open Set
open scoped NNReal

def intervalPathOnNonnegTime {E : Type u} [TopologicalSpace E] {T : ℝ≥0}
    (X : C(Set.Icc (0 : ℝ) (T : ℝ), E)) : C(Set.Iic T, E) :=
  ⟨fun v => X ⟨(v.1 : ℝ), v.1.coe_nonneg, v.2⟩, by fun_prop⟩

end PathLaws

end
