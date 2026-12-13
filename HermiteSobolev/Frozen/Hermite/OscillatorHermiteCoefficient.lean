-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import HermiteSobolev.Frozen.Space.Schwartz
public import HermiteSobolev.Frozen.Hermite.PlaneHermite
public import HermiteSobolev.Frozen.Hermite.Oscillator
import HermiteSobolev.Hermite.Oscillator

@[expose] public section

noncomputable section

namespace HermiteSobolev

open MeasureTheory
open scoped SchwartzMap

theorem oscillator_hermite_coefficient (f : Schwartz) (m n : ℕ) :
    Integrable (fun z => oscillator f z * planeHermite (m, n) z) volume ∧
    Integrable (fun z => f z * planeHermite (m, n) z) volume ∧
    (∫ z, oscillator f z * planeHermite (m, n) z) =
      2 * (1 + (m : ℝ) + (n : ℝ)) * ∫ z, f z * planeHermite (m, n) z :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact HermiteSobolev.oscillator_hermite_coefficient_provider f m n
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end HermiteSobolev

end

end
-- FROZEN_ANCHOR_SUFFIX_END
