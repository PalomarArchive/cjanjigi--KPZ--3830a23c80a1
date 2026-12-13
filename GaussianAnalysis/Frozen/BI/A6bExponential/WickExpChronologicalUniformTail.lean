-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GaussianAnalysis.MultipleIntegral.Exponential

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace GaussianAnalysis

theorem wickExp_chronological_uniform_tail
    {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω]
    (ν : Measure S) [SigmaFinite ν] (P : Measure Ω)
    (W : Lp ℝ 2 ((volume : Measure ℝ).prod ν) → Ω → ℝ)
    (hW : IsIsonormalProcess P W)
    (I : (n : ℕ) →
      Lp ℝ 2 (Measure.pi (fun _ : Fin n => (volume : Measure ℝ).prod ν)) →L[ℝ]
        Lp ℝ 2 P)
    (hI : ∀ n, IsOffDiagonalMultipleWienerIntegral
      ((volume : Measure ℝ).prod ν) P W n (I n))
    (k : Lp ℝ 2 ((volume : Measure ℝ).prod ν))
    (G : (n : ℕ) →
      Lp ℝ 2 (Measure.pi (fun _ : Fin n => (volume : Measure ℝ).prod ν)))
    (hG : ∀ n, (G n : (Fin n → ℝ × S) → ℝ) =ᵐ[
      Measure.pi (fun _ : Fin n => (volume : Measure ℝ).prod ν)]
        chronologicalTensorKernel (k : (ℝ × S) → ℝ) n)
    (R : ℝ) (hR : 0 ≤ R) (hbound : ‖k‖ ≤ R) (N : ℕ) :
    eLpNorm (fun ω => wickExp W k ω -
      ∑ n ∈ Finset.range (N + 1), (I n (G n) : Ω → ℝ) ω) 2 P ≤
      ENNReal.ofReal (Real.sqrt
        (∑' j : ℕ, R ^ (2 * (N + 1 + j)) / (Nat.factorial (N + 1 + j) : ℝ))) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact GaussianAnalysis.wickExp_chronological_uniform_tail_provider ν P W hW I hI k G hG R hR hbound N
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end GaussianAnalysis

end
-- FROZEN_ANCHOR_SUFFIX_END
