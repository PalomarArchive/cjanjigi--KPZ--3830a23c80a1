-- FROZEN_ANCHOR_PREFIX_BEGIN
module
public import Mathlib.Analysis.SpecialFunctions.PolarCoord

public import HermiteSobolev.Frozen.Space.Schwartz
public import HermiteSobolev.Frozen.Space.Inclusion
public import HermiteSobolev.Frozen.Space.SchwartzEmbedding
import HermiteSobolev.Space.CoreIdentification

@[expose] public section

noncomputable section

namespace HermiteSobolev

open MeasureTheory
open scoped SchwartzMap

theorem inclusion_schwartz (ι : Inclusion) (J : SchwartzEmbedding) (f : Schwartz) :
    ι.val (J.val f) = f.toLp 2 volume :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact HermiteSobolev.inclusion_schwartz_provider ι J f
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end HermiteSobolev

end

end
-- FROZEN_ANCHOR_SUFFIX_END
