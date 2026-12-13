module

public import HermiteSobolev.Frozen.Space.L2
public import HermiteSobolev.Frozen.Symmetry.Symmetry
public import HermiteSobolev.Frozen.Symmetry.IsL2Action

@[expose] public section

noncomputable section

namespace HermiteSobolev

abbrev L2Actions := {U : Symmetry → L2 ≃ₗᵢ[ℝ] L2 // IsL2Action U}

end HermiteSobolev

end

end
