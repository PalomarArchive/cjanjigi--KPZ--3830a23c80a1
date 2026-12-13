-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import HermiteSobolev.Frozen.Space.Schwartz
public import HermiteSobolev.Frozen.Hermite.Oscillator
public import HermiteSobolev.Frozen.Space.SchwartzEmbedding
import HermiteSobolev.Space.CoreNorms.SchwartzNormSqOscillator

@[expose] public section

noncomputable section

namespace HermiteSobolev

open MeasureTheory
open scoped SchwartzMap

theorem schwartz_norm_sq_oscillator (J : SchwartzEmbedding) (f : Schwartz) :
    Integrable (fun z => |oscillator (oscillator f) z| ^ 2) volume ∧
    ‖J.val f‖ ^ 2 = ∫ z, |oscillator (oscillator f) z| ^ 2 :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact HermiteSobolev.schwartz_norm_sq_oscillator_provider J f
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end HermiteSobolev

end

end
-- FROZEN_ANCHOR_SUFFIX_END
