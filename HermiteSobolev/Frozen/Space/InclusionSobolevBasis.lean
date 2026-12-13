-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import HermiteSobolev.Frozen.Space.Plane
public import HermiteSobolev.Frozen.Hermite.PlaneHermite
public import HermiteSobolev.Frozen.Space.SobolevBasis
public import HermiteSobolev.Frozen.Space.Inclusion
import HermiteSobolev.Space.Inclusion.InclusionSobolevBasis

@[expose] public section

noncomputable section

namespace HermiteSobolev

open MeasureTheory

theorem inclusion_sobolev_basis (ι : Inclusion) (i : ℕ × ℕ) :
    (ι.val (sobolevBasis i) : Plane → ℝ) =ᵐ[volume]
      fun z => (4 * (1 + (i.1 : ℝ) + (i.2 : ℝ)) ^ 2)⁻¹ * planeHermite i z :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact HermiteSobolev.inclusion_sobolev_basis_provider ι i
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end HermiteSobolev

end

end
-- FROZEN_ANCHOR_SUFFIX_END
