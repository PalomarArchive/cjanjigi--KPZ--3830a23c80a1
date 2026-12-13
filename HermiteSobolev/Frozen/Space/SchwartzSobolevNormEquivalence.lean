-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import HermiteSobolev.Frozen.Space.Schwartz
public import HermiteSobolev.Frozen.Space.HasWeightedSobolevNormSq
public import HermiteSobolev.Frozen.Space.SchwartzEmbedding
import HermiteSobolev.Space.SobolevEquivalence

@[expose] public section

noncomputable section

namespace HermiteSobolev

open scoped SchwartzMap

theorem schwartz_sobolev_norm_equivalence (J : SchwartzEmbedding) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ f : Schwartz,
      ∃ E, HasWeightedSobolevNormSq f E ∧
        c * E ≤ ‖J.val f‖ ^ 2 ∧ ‖J.val f‖ ^ 2 ≤ C * E :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact HermiteSobolev.schwartz_sobolev_norm_equivalence_provider J
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end HermiteSobolev

end

end
-- FROZEN_ANCHOR_SUFFIX_END
