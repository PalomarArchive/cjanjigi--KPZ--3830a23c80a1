-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GaussianAnalysis.Isonormal.JointRepresentative

@[expose] public section

open MeasureTheory Filter TopologicalSpace
open scoped Topology ENNReal

namespace GaussianAnalysis

theorem basisSeriesRepresentative_comp_eq_ae {H Ω ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Encodable ι]
    [MeasurableSpace H] [BorelSpace H] [MeasurableSpace Ω]
    {A : Type*} [MeasurableSpace A]
    (μ : Measure A) [SFinite μ]
    (P : Measure Ω) (b : HilbertBasis ι ℝ H)
    (W : H → Ω → ℝ) (hW : IsIsonormalProcess P W)
    (k : A → H) (hk : Measurable k)
    (q : A × Ω → ℝ) (hq : Measurable q)
    (hsection : ∀ᵐ a ∂μ,
      (fun ω => q (a, ω)) =ᵐ[P] W (k a)) :
    (fun z : A × Ω =>
      basisSeriesRepresentative b W (k z.1) z.2) =ᵐ[μ.prod P] q ∧
    (∀ᵐ ω ∂P, ∀ᵐ a ∂μ,
      basisSeriesRepresentative b W (k a) ω = q (a, ω)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact GaussianAnalysis.basisSeriesRepresentative_comp_eq_ae_provider μ P b W hW k hk q hq hsection
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end GaussianAnalysis

end
-- FROZEN_ANCHOR_SUFFIX_END
