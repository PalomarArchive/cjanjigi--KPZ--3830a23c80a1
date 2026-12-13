module

public import Mathlib.Topology.Order.Cadlag

@[expose] public section

open Set TopologicalSpace
open scoped Topology
universe u

namespace PathLaws.Cadlag

abbrev CadlagPath (E : Type u) [TopologicalSpace E] :=
  {f : ℝ → E // IsCadlag f}

end PathLaws.Cadlag

end
