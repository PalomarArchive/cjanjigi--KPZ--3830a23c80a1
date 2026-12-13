-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GaussianAnalysis.MultipleIntegral.TimeCellProducts

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace GaussianAnalysis

theorem gaussianCellProduct_eq_sum_offDiagonal
    {T Ω : Type*} [MeasurableSpace T] [MeasurableSpace Ω]
    (μ : Measure T) [SigmaFinite μ] (P : Measure Ω)
    (W : Lp ℝ 2 μ → Ω → ℝ) (hW : IsIsonormalProcess P W)
    (I : (n : ℕ) → Lp ℝ 2 (Measure.pi (fun _ : Fin n => μ)) →L[ℝ] Lp ℝ 2 P)
    (hI : ∀ n, IsOffDiagonalMultipleWienerIntegral μ P W n (I n))
    (m : ℕ) (A : Fin m → Set T) (hA : ∀ i, MeasurableSet (A i))
    (hdisj : Pairwise (Function.onFun Disjoint A))
    (f : Fin m → Lp ℝ 2 μ)
    (hf : ∀ i, ∀ᵐ z ∂μ, z ∉ A i → f i z = 0) :
    ∃ K : (n : ℕ) → Lp ℝ 2 (Measure.pi (fun _ : Fin n => μ)),
      (∀ n, (K n : (Fin n → T) → ℝ) =ᵐ[Measure.pi (fun _ : Fin n => μ)]
        distinctCellKernel (fun i => (f i : T → ℝ)) n) ∧
      gaussianCellProduct W f =ᵐ[P]
        (fun ω => ∑ n ∈ Finset.range (m + 1), (I n (K n) : Ω → ℝ) ω) ∧
      (∀ n, ‖I n (K n)‖ ^ 2 =
        ∑ a ∈ (Finset.univ : Finset (Fin n → Fin m)).filter StrictMono,
          ∏ i, ‖f (a i)‖ ^ 2) ∧
      (∀ n j, n ≠ j → inner ℝ (I n (K n)) (I j (K j)) = 0) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact GaussianAnalysis.gaussianCellProduct_eq_sum_offDiagonal_provider μ P W hW I hI m A hA hdisj f hf
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end GaussianAnalysis

end
-- FROZEN_ANCHOR_SUFFIX_END
