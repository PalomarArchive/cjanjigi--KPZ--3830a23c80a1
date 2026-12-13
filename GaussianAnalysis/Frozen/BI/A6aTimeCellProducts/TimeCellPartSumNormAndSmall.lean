-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GaussianAnalysis.MultipleIntegral.TimeCellProducts

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace GaussianAnalysis

theorem timeCellPart_sum_norm_and_small
    {S : Type*} [MeasurableSpace S] (ν : Measure S) [SigmaFinite ν]
    (k : Lp ℝ 2 ((volume : Measure ℝ).prod ν))
    (m : ℕ → ℕ) (C : (r : ℕ) → Fin (m r) → Set ℝ)
    (hC : ∀ r, IsOrderedTimeCells (C r))
    (hcover : ∀ r, TimeCellsCoverSupport ν (C r) k)
    (δ : ℕ → ℝ) (hδ : Tendsto δ atTop (𝓝 0))
    (hmesh : ∀ r, TimeCellMeshLE (C r) (δ r)) :
    (∀ r, (∑ i, timeCellPart ν (C r i) ((hC r).1 i) k) = k) ∧
    (∀ r, (∑ i, ‖timeCellPart ν (C r i) ((hC r).1 i) k‖ ^ 2) = ‖k‖ ^ 2) ∧
    (∀ r, Pairwise (fun i j => inner ℝ
      (timeCellPart ν (C r i) ((hC r).1 i) k)
      (timeCellPart ν (C r j) ((hC r).1 j) k) = 0)) ∧
    ∀ η : ℝ, 0 < η → ∀ᶠ r in atTop,
      ∀ i, ‖timeCellPart ν (C r i) ((hC r).1 i) k‖ ^ 2 < η :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact GaussianAnalysis.timeCellPart_sum_norm_and_small_provider ν k m C hC hcover δ hδ hmesh
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end GaussianAnalysis

end
-- FROZEN_ANCHOR_SUFFIX_END
