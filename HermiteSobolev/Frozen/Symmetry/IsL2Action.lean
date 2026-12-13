module

public import HermiteSobolev.Frozen.Space.Plane
public import HermiteSobolev.Frozen.Space.L2
public import HermiteSobolev.Frozen.Symmetry.Symmetry
public import HermiteSobolev.Frozen.Symmetry.PlaneAction

@[expose] public section

noncomputable section

namespace HermiteSobolev

open MeasureTheory

def IsL2Action (U : Symmetry → L2 ≃ₗᵢ[ℝ] L2) : Prop :=
  ∀ (q : Symmetry) (f : L2), (U q f : Plane → ℝ) =ᵐ[volume] planeAction q f

end HermiteSobolev

end

end
