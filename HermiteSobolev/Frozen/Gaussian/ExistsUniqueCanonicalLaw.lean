-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import HermiteSobolev.Frozen.Space.Inclusion
public import HermiteSobolev.Frozen.Space.HDual
public import HermiteSobolev.Frozen.Gaussian.IsCanonicalLaw
public import HermiteSobolev.Frozen.Space.InstBorelSpaceHDual
import HermiteSobolev.Gaussian.CanonicalLaw

@[expose] public section

noncomputable section

namespace HermiteSobolev

open MeasureTheory

theorem exists_unique_canonical_law (ι : Inclusion) :
    ∃! μ : Measure HDual, IsCanonicalLaw ι μ :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact HermiteSobolev.exists_unique_canonical_law_provider ι
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end HermiteSobolev

end

end
-- FROZEN_ANCHOR_SUFFIX_END
