-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import HermiteSobolev.Frozen.Space.Plane
public import HermiteSobolev.Frozen.Space.L2
public import HermiteSobolev.Frozen.Hermite.PlaneHermite
public import Mathlib.Analysis.InnerProductSpace.l2Space
import HermiteSobolev.Hermite.PlaneBasis

@[expose] public section

noncomputable section

namespace HermiteSobolev

open MeasureTheory

theorem plane_hermite_hilbert_basis :
    ∃! b : HilbertBasis (ℕ × ℕ) ℝ L2,
      ∀ i, (b i : Plane → ℝ) =ᵐ[volume] planeHermite i :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact HermiteSobolev.plane_hermite_hilbert_basis_provider
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end HermiteSobolev

end

end
-- FROZEN_ANCHOR_SUFFIX_END
