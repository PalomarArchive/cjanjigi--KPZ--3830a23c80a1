-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GaussianAnalysis.Isonormal.JointRepresentative

@[expose] public section

open MeasureTheory Filter TopologicalSpace
open scoped Topology ENNReal

namespace GaussianAnalysis

theorem integral_parameterized_image_ae {E F Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace Ω]
    [CompleteSpace E] [CompleteSpace F]
    {A : Type*} [MeasurableSpace A]
    (μ : Measure A) [SigmaFinite μ]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (T : E →L[ℝ] Lp F 2 P)
    (k : A → E) (hk : Integrable k μ)
    (r : A × Ω → F) (hr : StronglyMeasurable r)
    (hsection : ∀ᵐ a ∂μ,
      (fun ω => r (a, ω)) =ᵐ[P] (T (k a) : Ω → F)) :
    Integrable r (μ.prod P) ∧
    (∀ᵐ ω ∂P, Integrable (fun a => r (a, ω)) μ) ∧
    Integrable (fun ω => ∫ a, r (a, ω) ∂μ) P ∧
    MemLp (fun ω => ∫ a, r (a, ω) ∂μ) 2 P ∧
    (fun ω => ∫ a, r (a, ω) ∂μ) =ᵐ[P]
      (T (∫ a, k a ∂μ) : Ω → F) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact GaussianAnalysis.integral_parameterized_image_ae_provider μ P T k hk r hr hsection
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end GaussianAnalysis

end
-- FROZEN_ANCHOR_SUFFIX_END
