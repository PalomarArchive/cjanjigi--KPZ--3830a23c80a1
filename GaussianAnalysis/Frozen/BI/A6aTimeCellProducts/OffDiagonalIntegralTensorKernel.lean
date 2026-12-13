-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GaussianAnalysis.MultipleIntegral.TimeCellProductsAux

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace GaussianAnalysis

theorem offDiagonal_integral_tensorKernel
    {T Ω : Type*} [MeasurableSpace T] [MeasurableSpace Ω]
    (μ : Measure T) [SigmaFinite μ] (P : Measure Ω)
    (W : Lp ℝ 2 μ → Ω → ℝ) (hW : IsIsonormalProcess P W)
    (n : ℕ)
    (I : Lp ℝ 2 (Measure.pi (fun _ : Fin n => μ)) →L[ℝ] Lp ℝ 2 P)
    (hI : IsOffDiagonalMultipleWienerIntegral μ P W n I)
    (A : Fin n → Set T) (hA : ∀ i, MeasurableSet (A i))
    (hdisj : Pairwise (Function.onFun Disjoint A))
    (f : Fin n → Lp ℝ 2 μ)
    (hf : ∀ i, ∀ᵐ z ∂μ, z ∉ A i → f i z = 0) :
    MemLp (fun ω => ∏ i, W (f i) ω) 2 P ∧
    ∃ K : Lp ℝ 2 (Measure.pi (fun _ : Fin n => μ)),
      (K : (Fin n → T) → ℝ) =ᵐ[Measure.pi (fun _ : Fin n => μ)]
        tensorKernel (fun i => (f i : T → ℝ)) ∧
      (I K : Ω → ℝ) =ᵐ[P] (fun ω => ∏ i, W (f i) ω) ∧
      ‖I K‖ ^ 2 = ∏ i, ‖f i‖ ^ 2 :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact GaussianAnalysis.offDiagonal_integral_tensorKernel_provider μ P W hW n I hI A hA hdisj f hf
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end GaussianAnalysis

end
-- FROZEN_ANCHOR_SUFFIX_END
