module

public import PathLaws.Frozen.KH.Cadlag.CadlagPath

@[expose] public section

open Set TopologicalSpace
open scoped Topology
universe u

namespace PathLaws.Cadlag

def denseRestriction {E : Type u} [TopologicalSpace E]
    (D : Set ℝ) (F : CadlagPath E) : D → E :=
  fun t => F.1 t.1

end PathLaws.Cadlag

end
