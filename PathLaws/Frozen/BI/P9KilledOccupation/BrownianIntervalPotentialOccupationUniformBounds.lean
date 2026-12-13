-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Brownian.KilledOccupation

@[expose] public section

namespace PathLaws

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

theorem brownian_intervalPotentialOccupation_uniform_bounds
    (p : ℝ) (hp : 1 ≤ p) (A K : ℝ≥0) :
    ∃ C : ℝ≥0, ∀ (W : ProbabilityMeasure C(ℝ≥0, ℝ)),
      IsBrownianReal (fun u w => w u) W.toMeasure →
      ∀ ε : ℝ≥0, 0 < ε →
      ∀ (V : ℝ → ℝ≥0), Measurable V →
      (∫⁻ b : ℝ, (V b : ℝ≥0∞)) ≤ 1 →
      (∀ b : ℝ, (A : ℝ) * (ε : ℝ) < |b| → V b = 0) →
      (∀ b : ℝ, V b ≤ K / ε) →
      ∀ (d : ℝ) (T : ℝ≥0) (σ τ : C(ℝ≥0, ℝ) → ℝ≥0),
      Measurable σ → Measurable τ →
      (∀ᵐ w ∂W.toMeasure, σ w ≤ τ w ∧
        τ w ≤ hittingBtwn (varianceTwoPathEvalReal d)
          ({0} : Set ℝ) 0 T w) →
      (∀ w,
        intervalPotentialOccupation V (varianceTwoPathEvalReal d) σ τ w ≠ ⊤ ∧
        intervalPotentialOccupation (fun b => V b ^ 2)
          (varianceTwoPathEvalReal d) σ τ w ≠ ⊤) ∧
      MemLp (fun w =>
        (intervalPotentialOccupation V
          (varianceTwoPathEvalReal d) σ τ w).toReal)
        (ENNReal.ofReal p) W.toMeasure ∧
      MemLp (fun w =>
        (intervalPotentialOccupation (fun b => V b ^ 2)
          (varianceTwoPathEvalReal d) σ τ w).toReal)
        (ENNReal.ofReal p) W.toMeasure ∧
      eLpNorm (fun w =>
          (intervalPotentialOccupation V
            (varianceTwoPathEvalReal d) σ τ w).toReal)
          (ENNReal.ofReal p) W.toMeasure ≤ (C * ε : ℝ≥0) ∧
      eLpNorm (fun w =>
          (intervalPotentialOccupation (fun b => V b ^ 2)
            (varianceTwoPathEvalReal d) σ τ w).toReal)
          (ENNReal.ofReal p) W.toMeasure ≤ (C : ℝ≥0∞) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.brownian_intervalPotentialOccupation_uniform_bounds_provider p hp A K
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws

end
-- FROZEN_ANCHOR_SUFFIX_END
