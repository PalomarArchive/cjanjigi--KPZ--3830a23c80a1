module

public import PathLaws.Frozen.KH.Cadlag.CadlagPath
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

open Set TopologicalSpace
open scoped Topology
universe u

namespace PathLaws.Cadlag

def profileProjection {ι : Type*} (t : ι → ℝ)
    (F : CadlagPath C(ℝ, ℝ)) : C(ℝ, ι → ℝ) :=
  ContinuousMap.pi (fun i => F.1 (t i))

end PathLaws.Cadlag

end
