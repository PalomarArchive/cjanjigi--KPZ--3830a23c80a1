-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import HermiteSobolev.Frozen.Hermite.Hermite
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import HermiteSobolev.Hermite.Completeness

@[expose] public section

noncomputable section

namespace HermiteSobolev

open MeasureTheory

theorem hermite_hilbert_basis :
    ∃! b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)),
      ∀ n, (b n : ℝ → ℝ) =ᵐ[volume] hermite n :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact HermiteSobolev.hermite_hilbert_basis_provider
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end HermiteSobolev

end

end
-- FROZEN_ANCHOR_SUFFIX_END
