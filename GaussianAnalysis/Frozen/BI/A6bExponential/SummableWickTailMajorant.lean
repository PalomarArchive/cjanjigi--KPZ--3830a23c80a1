-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GaussianAnalysis.MultipleIntegral.Exponential

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace GaussianAnalysis

theorem summable_wick_tail_majorant (R : ℝ) :
    HasSum (fun n : ℕ => R ^ (2 * n) / (Nat.factorial n : ℝ))
      (Real.exp (R ^ 2)) ∧
    Summable (fun n : ℕ => Real.sqrt (R ^ (2 * n) / (Nat.factorial n : ℝ))) ∧
    Tendsto (fun N : ℕ => Real.sqrt
      (∑' j : ℕ, R ^ (2 * (N + 1 + j)) / (Nat.factorial (N + 1 + j) : ℝ)))
      atTop (𝓝 0) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact GaussianAnalysis.summable_wick_tail_majorant_provider R
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end GaussianAnalysis

end
-- FROZEN_ANCHOR_SUFFIX_END
