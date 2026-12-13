-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GaussianAnalysis.MultipleIntegral.Exponential

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace GaussianAnalysis

theorem exists_wickExp_symmetric_expansion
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
    ∃ (F : (n : ℕ) →
        Lp ℝ 2 (Measure.pi (fun _ : Fin n => (volume : Measure ℝ).prod ν)))
      (E : Lp ℝ 2 P),
      (∀ n, (F n : (Fin n → ℝ × S) → ℝ) =ᵐ[
        Measure.pi (fun _ : Fin n => (volume : Measure ℝ).prod ν)]
          tensorKernel (fun _ => (k : (ℝ × S) → ℝ))) ∧
      (E : Ω → ℝ) =ᵐ[P] wickExp W k ∧
      (I 0 (F 0) : Ω → ℝ) =ᵐ[P] (fun _ => 1) ∧
      (∀ n, ‖I n (F n)‖ ^ 2 = (Nat.factorial n : ℝ) * ‖k‖ ^ (2 * n)) ∧
      (∀ n j, n ≠ j → inner ℝ (I n (F n)) (I j (F j)) = 0) ∧
      Summable (fun n => ‖(Nat.factorial n : ℝ)⁻¹ • I n (F n)‖) ∧
      HasSum (fun n => (Nat.factorial n : ℝ)⁻¹ • I n (F n)) E :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact GaussianAnalysis.exists_wickExp_symmetric_expansion_provider ν P W hW I hI k
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end GaussianAnalysis

end
-- FROZEN_ANCHOR_SUFFIX_END
