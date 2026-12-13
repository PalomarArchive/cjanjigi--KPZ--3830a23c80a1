-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import HermiteSobolev.Frozen.Space.L2
public import HermiteSobolev.Frozen.Space.H
public import HermiteSobolev.Frozen.Space.Inclusion
public import HermiteSobolev.Frozen.Space.HDual
public import HermiteSobolev.Frozen.Gaussian.Evaluation
public import HermiteSobolev.Frozen.Gaussian.CanonicalMeasure
public import HermiteSobolev.Frozen.Gaussian.IsWhiteNoise
import HermiteSobolev.Gaussian.WhiteNoiseExtension

@[expose] public section

noncomputable section

namespace HermiteSobolev

theorem exists_white_noise_extension (ι : Inclusion) (μ : CanonicalMeasure ι) :
    ∃ W : L2 → HDual → ℝ, IsWhiteNoise μ.val W ∧
      ∀ (f : H) (φ : HDual), W (ι.val f) φ = evaluation f φ :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact HermiteSobolev.exists_white_noise_extension_provider ι μ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end HermiteSobolev

end

end
-- FROZEN_ANCHOR_SUFFIX_END
