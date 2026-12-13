-- FROZEN_ANCHOR_PREFIX_BEGIN
module
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

public import HermiteSobolev.Frozen.Space.Schwartz
public import HermiteSobolev.Frozen.Hermite.PlaneHermite
import HermiteSobolev.Hermite.Parseval

@[expose] public section

noncomputable section

namespace HermiteSobolev

open MeasureTheory
open scoped SchwartzMap

theorem schwartz_hermite_summable (f : Schwartz) (ℓ : ℕ) :
    (∀ i : ℕ × ℕ, Integrable (fun z => planeHermite i z * f z) volume) ∧
    Summable (fun i : ℕ × ℕ => (1 + (i.1 : ℝ) + (i.2 : ℝ)) ^ (2 * ℓ) *
      (∫ z, planeHermite i z * f z) ^ 2) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact HermiteSobolev.schwartz_hermite_summable_provider f ℓ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end HermiteSobolev

end

end
-- FROZEN_ANCHOR_SUFFIX_END
