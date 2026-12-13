module

public import PathLaws.Frozen.KH.Cadlag.CadlagPath

@[expose] public section

open Set TopologicalSpace
open scoped Topology
universe u

namespace PathLaws.Cadlag

def eval {E : Type u} [TopologicalSpace E] (t : ℝ) (F : CadlagPath E) : E :=
  F.1 t

end PathLaws.Cadlag

end
