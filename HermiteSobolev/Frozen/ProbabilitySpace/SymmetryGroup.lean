module

public import HermiteSobolev.Frozen.Symmetry.Symmetry
public import Mathlib.Topology.Homeomorph.Defs
public import Mathlib.Algebra.Group.Subgroup.Basic

@[expose] public section

noncomputable section

namespace HermiteSobolev

def symmetryGroup {Ω : Type*} [TopologicalSpace Ω]
    (G : Symmetry → Ω ≃ₜ Ω) : Subgroup (Ω ≃ₜ Ω) := Subgroup.closure (Set.range G)

end HermiteSobolev

end

end
