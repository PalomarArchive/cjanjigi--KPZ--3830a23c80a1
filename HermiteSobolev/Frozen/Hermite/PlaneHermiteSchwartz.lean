-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import HermiteSobolev.Frozen.Space.Schwartz
public import HermiteSobolev.Frozen.Hermite.PlaneHermite
import HermiteSobolev.Hermite.PlaneSchwartz

@[expose] public section

noncomputable section

namespace HermiteSobolev

open scoped SchwartzMap

theorem plane_hermite_schwartz (i : ℕ × ℕ) :
    ∃! e : Schwartz, ∀ z, e z = planeHermite i z :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact HermiteSobolev.plane_hermite_schwartz_provider i
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end HermiteSobolev

end

end
-- FROZEN_ANCHOR_SUFFIX_END
