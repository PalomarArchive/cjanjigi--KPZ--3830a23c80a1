-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GaussianAnalysis.MultipleIntegral.TimeCellProductsAux

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace GaussianAnalysis

theorem exists_tensorKernel_lp
    {T : Type*} [MeasurableSpace T] (μ : Measure T) [SigmaFinite μ]
    (n : ℕ) (f : Fin n → Lp ℝ 2 μ) :
    ∃ K : Lp ℝ 2 (Measure.pi (fun _ : Fin n => μ)),
      (K : (Fin n → T) → ℝ) =ᵐ[Measure.pi (fun _ : Fin n => μ)]
        tensorKernel (fun i => (f i : T → ℝ)) ∧
      ‖K‖ ^ 2 = ∏ i, ‖f i‖ ^ 2 :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact GaussianAnalysis.exists_tensorKernel_lp_provider μ n f
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end GaussianAnalysis

end
-- FROZEN_ANCHOR_SUFFIX_END
