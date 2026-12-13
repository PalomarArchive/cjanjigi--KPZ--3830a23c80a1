-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import HermiteSobolev.Frozen.Hermite.GroundHermite
public import HermiteSobolev.Frozen.Hermite.CreationSchwartz
public import HermiteSobolev.Frozen.Hermite.Hermite
import HermiteSobolev.Hermite.Schwartz.CreationSchwartz

@[expose] public section

noncomputable section

namespace HermiteSobolev

open scoped SchwartzMap

theorem hermite_creation_schwartz :
    ∃ e₀ : SchwartzMap ℝ ℝ, (∀ x, e₀ x = groundHermite x) ∧
      ∀ (n : ℕ) (x : ℝ), hermite n x =
        ((Real.rpow 2 ((n : ℝ) / 2) * Real.sqrt (n.factorial : ℝ))⁻¹ •
          (creationSchwartz^[n]) e₀) x :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact HermiteSobolev.hermite_creation_schwartz_provider
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end HermiteSobolev

end

end
-- FROZEN_ANCHOR_SUFFIX_END
