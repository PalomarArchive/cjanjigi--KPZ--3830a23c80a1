module

public import HermiteSobolev.Frozen.Space.L2
public import HermiteSobolev.Frozen.Hermite.PlaneHermite
public import HermiteSobolev.Frozen.Space.HermiteWeight
public import HermiteSobolev.Frozen.Space.H

@[expose] public section

noncomputable section

namespace HermiteSobolev

open MeasureTheory

def IsInclusion (ι : H →L[ℝ] L2) : Prop :=
  ∀ (h : H) (i : ℕ × ℕ),
    Integrable (fun z => ι h z * planeHermite i z) volume ∧
    (∫ z, ι h z * planeHermite i z) = h i / hermiteWeight i

end HermiteSobolev

end

end
