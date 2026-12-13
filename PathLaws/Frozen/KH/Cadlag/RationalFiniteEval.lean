module

public import PathLaws.Frozen.KH.Cadlag.CadlagPath
public import Mathlib.Topology.Instances.Rat

@[expose] public section

open Set TopologicalSpace
open scoped Topology
universe u

namespace PathLaws.Cadlag

def rationalFiniteEval {E : Type u} [TopologicalSpace E]
    (A : Finset ℚ) (F : CadlagPath E) : A → E :=
  fun q => F.1 (q.1 : ℝ)

end PathLaws.Cadlag

end
