-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GaussianAnalysis.MultipleIntegral.Exponential

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace GaussianAnalysis

theorem exists_wickExp_chronological_expansion
    {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω]
    (ν : Measure S) [SigmaFinite ν] (P : Measure Ω)
    (W : Lp ℝ 2 ((volume : Measure ℝ).prod ν) → Ω → ℝ)
    (hW : IsIsonormalProcess P W)
    (I : (n : ℕ) →
      Lp ℝ 2 (Measure.pi (fun _ : Fin n => (volume : Measure ℝ).prod ν)) →L[ℝ]
        Lp ℝ 2 P)
    (hI : ∀ n, IsOffDiagonalMultipleWienerIntegral
      ((volume : Measure ℝ).prod ν) P W n (I n))
    (k : Lp ℝ 2 ((volume : Measure ℝ).prod ν)) :
    ∃ (G : (n : ℕ) →
        Lp ℝ 2 (Measure.pi (fun _ : Fin n => (volume : Measure ℝ).prod ν)))
      (E : Lp ℝ 2 P),
      (∀ n, (G n : (Fin n → ℝ × S) → ℝ) =ᵐ[
        Measure.pi (fun _ : Fin n => (volume : Measure ℝ).prod ν)]
          chronologicalTensorKernel (k : (ℝ × S) → ℝ) n) ∧
      (E : Ω → ℝ) =ᵐ[P] wickExp W k ∧
      (I 0 (G 0) : Ω → ℝ) =ᵐ[P] (fun _ => 1) ∧
      (∀ n, ‖I n (G n)‖ ^ 2 = ‖k‖ ^ (2 * n) / (Nat.factorial n : ℝ)) ∧
      (∀ n j, n ≠ j → inner ℝ (I n (G n)) (I j (G j)) = 0) ∧
      Summable (fun n => ‖I n (G n)‖) ∧
      HasSum (fun n => I n (G n)) E :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact GaussianAnalysis.exists_wickExp_chronological_expansion_provider ν P W hW I hI k
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end GaussianAnalysis

end
-- FROZEN_ANCHOR_SUFFIX_END
