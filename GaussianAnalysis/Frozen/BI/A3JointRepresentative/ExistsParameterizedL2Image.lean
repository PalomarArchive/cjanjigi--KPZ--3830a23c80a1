-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GaussianAnalysis.Isonormal.JointRepresentative

@[expose] public section

open MeasureTheory Filter TopologicalSpace
open scoped Topology ENNReal

namespace GaussianAnalysis

theorem exists_parameterized_l2_image {E F Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace Ω]
    [CompleteSpace F]
    {A : Type*} [MeasurableSpace A]
    (μ : Measure A) [SigmaFinite μ]
    (P : Measure Ω) [SigmaFinite P]
    (T : E →L[ℝ] Lp F 2 P)
    (k : A → E) (hk : MemLp k 2 μ) :
    ∃ r : A × Ω → F,
      StronglyMeasurable r ∧
      MemLp r 2 (μ.prod P) ∧
      (∀ᵐ a ∂μ,
        (fun ω => r (a, ω)) =ᵐ[P] (T (k a) : Ω → F)) ∧
      eLpNorm r 2 (μ.prod P) ≤
        ENNReal.ofReal ‖T‖ * eLpNorm k 2 μ :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact GaussianAnalysis.exists_parameterized_l2_image_provider μ P T k hk
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end GaussianAnalysis

end
-- FROZEN_ANCHOR_SUFFIX_END
