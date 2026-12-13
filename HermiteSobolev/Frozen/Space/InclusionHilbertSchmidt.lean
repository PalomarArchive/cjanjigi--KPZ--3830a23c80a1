-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import HermiteSobolev.Frozen.Space.SobolevBasis
public import HermiteSobolev.Frozen.Space.Inclusion
public import HermiteSobolev.Frozen.Space.IsHilbertSchmidt
import HermiteSobolev.Space.HilbertSchmidt

@[expose] public section

noncomputable section

namespace HermiteSobolev

theorem inclusion_hilbert_schmidt (ι : Inclusion) :
    IsHilbertSchmidt sobolevBasis ι.val ∧
    Summable (fun i : ℕ × ℕ => (16 * (1 + (i.1 : ℝ) + (i.2 : ℝ)) ^ 4)⁻¹) ∧
    (∑' i : ℕ × ℕ, ‖ι.val (sobolevBasis i)‖ ^ 2) =
      ∑' m : ℕ, ∑' n : ℕ, (16 * (1 + (m : ℝ) + (n : ℝ)) ^ 4)⁻¹ :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact HermiteSobolev.inclusion_hilbert_schmidt_provider ι
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end HermiteSobolev

end

end
-- FROZEN_ANCHOR_SUFFIX_END
