-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GaussianAnalysis.MultipleIntegral.TimeCellProducts

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace GaussianAnalysis

theorem distinctCellKernel_tendsto_chronological
    {S : Type*} [MeasurableSpace S] (ν : Measure S) [SigmaFinite ν]
    (k : Lp ℝ 2 ((volume : Measure ℝ).prod ν))
    (m : ℕ → ℕ) (C : (r : ℕ) → Fin (m r) → Set ℝ)
    (hC : ∀ r, IsOrderedTimeCells (C r))
    (hcover : ∀ r, TimeCellsCoverSupport ν (C r) k)
    (δ : ℕ → ℝ) (hδ : Tendsto δ atTop (𝓝 0))
    (hmesh : ∀ r, TimeCellMeshLE (C r) (δ r))
    (n : ℕ) :
    Tendsto (fun r => eLpNorm (fun z =>
      distinctCellKernel
        (fun i => (timeCellPart ν (C r i) ((hC r).1 i) k : (ℝ × S) → ℝ)) n z -
      chronologicalTensorKernel (k : (ℝ × S) → ℝ) n z)
      2 (Measure.pi (fun _ : Fin n => (volume : Measure ℝ).prod ν))) atTop (𝓝 0) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact GaussianAnalysis.distinctCellKernel_tendsto_chronological_provider ν k m C hC hcover δ hδ hmesh n
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end GaussianAnalysis

end
-- FROZEN_ANCHOR_SUFFIX_END
