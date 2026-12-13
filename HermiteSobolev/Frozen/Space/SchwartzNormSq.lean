-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import HermiteSobolev.Frozen.Space.Schwartz
public import HermiteSobolev.Frozen.Hermite.PlaneHermite
public import HermiteSobolev.Frozen.Space.SchwartzEmbedding
import HermiteSobolev.Space.CoreNorms

@[expose] public section

noncomputable section

namespace HermiteSobolev

open MeasureTheory
open scoped SchwartzMap

theorem schwartz_norm_sq (J : SchwartzEmbedding) (f : Schwartz) :
    (∀ i : ℕ × ℕ, Integrable (fun z => f z * planeHermite i z) volume) ∧
    Summable (fun i : ℕ × ℕ => 16 * (1 + (i.1 : ℝ) + (i.2 : ℝ)) ^ 4 *
      (∫ z, f z * planeHermite i z) ^ 2) ∧
    ‖J.val f‖ ^ 2 = ∑' m : ℕ, ∑' n : ℕ,
      16 * (1 + (m : ℝ) + (n : ℝ)) ^ 4 *
        (∫ z, f z * planeHermite (m, n) z) ^ 2 :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact HermiteSobolev.schwartz_norm_sq_provider J f
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end HermiteSobolev

end

end
-- FROZEN_ANCHOR_SUFFIX_END
