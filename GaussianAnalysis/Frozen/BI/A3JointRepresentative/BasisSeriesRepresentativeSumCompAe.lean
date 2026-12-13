-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GaussianAnalysis.Isonormal.JointRepresentative

@[expose] public section

open MeasureTheory Filter TopologicalSpace
open scoped Topology ENNReal

namespace GaussianAnalysis

theorem basisSeriesRepresentative_sum_comp_ae {H Ω ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Encodable ι]
    [MeasurableSpace H] [BorelSpace H] [MeasurableSpace Ω]
    {A : Type*} [MeasurableSpace A]
    (μ : Measure A) [SFinite μ]
    (P : Measure Ω) (b : HilbertBasis ι ℝ H)
    (W : H → Ω → ℝ) (hW : IsIsonormalProcess P W)
    (n : ℕ) (c : A → Fin n → ℝ) (k : A → Fin n → H)
    (hc : ∀ i, Measurable (fun a => c a i))
    (hk : ∀ i, Measurable (fun a => k a i)) :
    (∀ᵐ z ∂μ.prod P,
      basisSeriesRepresentative b W
          (∑ i, c z.1 i • k z.1 i) z.2 =
        ∑ i, c z.1 i *
          basisSeriesRepresentative b W (k z.1 i) z.2) ∧
    (∀ᵐ ω ∂P, ∀ᵐ a ∂μ,
      basisSeriesRepresentative b W (∑ i, c a i • k a i) ω =
        ∑ i, c a i * basisSeriesRepresentative b W (k a i) ω) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact GaussianAnalysis.basisSeriesRepresentative_sum_comp_ae_provider μ P b W hW n c k hc hk
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end GaussianAnalysis

end
-- FROZEN_ANCHOR_SUFFIX_END
