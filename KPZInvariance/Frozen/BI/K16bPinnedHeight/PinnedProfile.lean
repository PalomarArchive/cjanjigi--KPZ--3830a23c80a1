module

public import KPZInvariance.Frozen.BI.K18MainTheorem.PositiveProfile
public import Mathlib.Topology.Algebra.Field

@[expose] public section

namespace KPZInvariance

noncomputable def pinnedProfile (u : PositiveProfile) : PositiveProfile :=
  ⟨⟨fun x => u.1 x / u.1 0, u.1.continuous.div_const _⟩,
    fun x => div_pos (u.2 x) (u.2 0)⟩

end KPZInvariance

end
