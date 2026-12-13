-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GaussianAnalysis.MultipleIntegral.Exponential

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace GaussianAnalysis

theorem gaussianCellProduct_tendsto_wickExp
    {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [MeasurableSpace Ω] (P : Measure Ω) (W : H → Ω → ℝ)
    (hW : IsIsonormalProcess P W) (k : H)
    (m : ℕ → ℕ) (f : (r : ℕ) → Fin (m r) → H)
    (hsum : ∀ r, (∑ i, f r i) = k)
    (horth : ∀ r, Pairwise (fun i j => inner ℝ (f r i) (f r j) = 0))
    (hsmall : ∀ η : ℝ, 0 < η → ∀ᶠ r in atTop, ∀ i, ‖f r i‖ ^ 2 < η) :
    (∀ r, MemLp (gaussianCellProduct W (f r)) 2 P) ∧
    MemLp (wickExp W k) 2 P ∧
    Tendsto (fun r => eLpNorm
      (fun ω => wickExp W k ω - gaussianCellProduct W (f r) ω) 2 P)
      atTop (𝓝 0) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact GaussianAnalysis.gaussianCellProduct_tendsto_wickExp_provider P W hW k m f hsum horth hsmall
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end GaussianAnalysis

end
-- FROZEN_ANCHOR_SUFFIX_END
