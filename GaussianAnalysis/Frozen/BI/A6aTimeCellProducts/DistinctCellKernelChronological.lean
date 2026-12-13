-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GaussianAnalysis.MultipleIntegral.TimeCellProducts

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace GaussianAnalysis

theorem distinctCellKernel_chronological
    {S : Type*} [MeasurableSpace S] (ν : Measure S) [SigmaFinite ν]
    (m n : ℕ) (C : Fin m → Set ℝ) (hC : IsOrderedTimeCells C)
    (f : Fin m → Lp ℝ 2 ((volume : Measure ℝ).prod ν))
    (hf : ∀ i, ∀ᵐ z ∂((volume : Measure ℝ).prod ν), z.1 ∉ C i → f i z = 0) :
    ∀ᵐ z ∂(Measure.pi (fun _ : Fin n => (volume : Measure ℝ).prod ν)),
      ¬ StrictMono (fun i => (z i).1) →
        distinctCellKernel (fun i => (f i : (ℝ × S) → ℝ)) n z = 0 :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact GaussianAnalysis.distinctCellKernel_chronological_provider ν m n C hC f hf
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end GaussianAnalysis

end
-- FROZEN_ANCHOR_SUFFIX_END
