-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GaussianAnalysis.MultipleIntegral.TimeCellProducts

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace GaussianAnalysis

theorem gaussianCellProduct_moments_and_error
    {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [MeasurableSpace Ω] (P : Measure Ω) (W : H → Ω → ℝ)
    (hW : IsIsonormalProcess P W) (m : ℕ) (f : Fin m → H)
    (hf : Pairwise (fun i j => inner ℝ (f i) (f j) = 0)) :
    MemLp (gaussianCellProduct W f) 2 P ∧
    MemLp (fun ω => wickExp W (∑ i, f i) ω - gaussianCellProduct W f ω) 2 P ∧
    Integrable (fun ω => gaussianCellProduct W f ω ^ 2) P ∧
    Integrable (fun ω => wickExp W (∑ i, f i) ω * gaussianCellProduct W f ω) P ∧
    Integrable (fun ω =>
      (wickExp W (∑ i, f i) ω - gaussianCellProduct W f ω) ^ 2) P ∧
    (∫ ω, gaussianCellProduct W f ω ^ 2 ∂P) = ∏ i, (1 + ‖f i‖ ^ 2) ∧
    (∫ ω, wickExp W (∑ i, f i) ω * gaussianCellProduct W f ω ∂P) =
      ∏ i, (1 + ‖f i‖ ^ 2) ∧
    (∫ ω, (wickExp W (∑ i, f i) ω - gaussianCellProduct W f ω) ^ 2 ∂P) =
      Real.exp (‖∑ i, f i‖ ^ 2) - ∏ i, (1 + ‖f i‖ ^ 2) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact GaussianAnalysis.gaussianCellProduct_moments_and_error_provider P W hW m f hf
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end GaussianAnalysis

end
-- FROZEN_ANCHOR_SUFFIX_END
