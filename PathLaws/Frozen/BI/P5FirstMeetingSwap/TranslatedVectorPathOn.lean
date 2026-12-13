module

public import PathLaws.Frozen.BI.P4ProductStrongMarkov.BrownianVectorPathOn
public import Mathlib.Topology.ContinuousMap.Algebra

@[expose] public section

open scoped NNReal

namespace PathLaws

def translatedVectorPathOn {ι : Type*} (T : ℝ≥0) (x : ι → ℝ)
    (w : ι → C(ℝ≥0, ℝ)) : ι → C(Set.Iic T, ℝ) :=
  fun i => ContinuousMap.const (Set.Iic T) (x i) + brownianVectorPathOn T w i

end PathLaws

end
