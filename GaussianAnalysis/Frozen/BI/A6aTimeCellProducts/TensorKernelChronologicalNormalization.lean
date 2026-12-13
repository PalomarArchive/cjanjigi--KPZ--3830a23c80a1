-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GaussianAnalysis.MultipleIntegral.TimeCellProducts

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace GaussianAnalysis

theorem tensorKernel_chronological_normalization
    {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω]
    (ν : Measure S) [SigmaFinite ν] (P : Measure Ω)
    (W : Lp ℝ 2 ((volume : Measure ℝ).prod ν) → Ω → ℝ) (hW : IsIsonormalProcess P W)
    (n : ℕ)
    (I : Lp ℝ 2 (Measure.pi (fun _ : Fin n => (volume : Measure ℝ).prod ν)) →L[ℝ] Lp ℝ 2 P)
    (hI : IsOffDiagonalMultipleWienerIntegral ((volume : Measure ℝ).prod ν) P W n I)
    (k : Lp ℝ 2 ((volume : Measure ℝ).prod ν)) :
    ∃ F G : Lp ℝ 2 (Measure.pi (fun _ : Fin n => (volume : Measure ℝ).prod ν)),
      (F : (Fin n → ℝ × S) → ℝ) =ᵐ[Measure.pi (fun _ : Fin n => (volume : Measure ℝ).prod ν)]
        tensorKernel (fun _ => (k : (ℝ × S) → ℝ)) ∧
      (G : (Fin n → ℝ × S) → ℝ) =ᵐ[Measure.pi (fun _ : Fin n => (volume : Measure ℝ).prod ν)]
        chronologicalTensorKernel (k : (ℝ × S) → ℝ) n ∧
      I F = (Nat.factorial n : ℝ) • I G ∧
      ‖F‖ ^ 2 = ‖k‖ ^ (2 * n) ∧
      ‖G‖ ^ 2 = ‖k‖ ^ (2 * n) / (Nat.factorial n : ℝ) ∧
      ‖I F‖ ^ 2 = (Nat.factorial n : ℝ) * ‖k‖ ^ (2 * n) ∧
      ‖I G‖ ^ 2 = ‖k‖ ^ (2 * n) / (Nat.factorial n : ℝ) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact GaussianAnalysis.tensorKernel_chronological_normalization_provider ν P W hW n I hI k
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end GaussianAnalysis

end
-- FROZEN_ANCHOR_SUFFIX_END
