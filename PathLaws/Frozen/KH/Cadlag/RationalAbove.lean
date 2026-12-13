module

public import Mathlib.Topology.Instances.Rat

@[expose] public section

open Filter Set TopologicalSpace
open scoped Topology
universe u

namespace PathLaws.Cadlag

def rationalAbove (l : ℝ) : Filter ℚ :=
  Filter.comap ((↑) : ℚ → ℝ) (𝓝[>] l)

end PathLaws.Cadlag

end
