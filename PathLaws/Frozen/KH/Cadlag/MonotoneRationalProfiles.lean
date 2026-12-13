module

public import PathLaws.Frozen.KH.Cadlag.PinnedProfiles
public import PathLaws.Frozen.KH.Cadlag.MonotoneIncrements
public import Mathlib.Topology.Instances.Rat

@[expose] public section

open Set TopologicalSpace
open scoped Topology
universe u

namespace PathLaws.Cadlag

abbrev MonotoneRationalProfiles :=
  {f : ℚ → C(ℝ, ℝ) // pinned_profiles f ∧ monotone_increments f}

end PathLaws.Cadlag

end
