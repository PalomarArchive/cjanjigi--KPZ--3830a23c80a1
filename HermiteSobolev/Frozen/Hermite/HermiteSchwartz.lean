-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import HermiteSobolev.Frozen.Hermite.Hermite
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import HermiteSobolev.Hermite.Schwartz

@[expose] public section

noncomputable section

namespace HermiteSobolev

open scoped SchwartzMap

theorem hermite_schwartz (n : ℕ) :
    ∃! e : SchwartzMap ℝ ℝ, ∀ x, e x = hermite n x :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact HermiteSobolev.hermite_schwartz_provider n
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end HermiteSobolev

end

end
-- FROZEN_ANCHOR_SUFFIX_END
