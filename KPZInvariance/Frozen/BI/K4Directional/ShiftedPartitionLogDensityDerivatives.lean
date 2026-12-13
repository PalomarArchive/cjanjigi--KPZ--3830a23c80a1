-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZInvariance.Mollified.DirectionalSections

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace KPZInvariance

theorem shifted_partition_log_density_derivatives {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (L c : X → ℝ)
    (hL : Measurable L) (hpos : ∀ X₁, 0 < L X₁) (hfinite : Integrable L μ)
    (hc : Measurable c) (M : ℝ) (hM : ∀ X₁, |c X₁| ≤ M) :
    shiftedPathDomain μ L c = univ ∧
    ContDiff ℝ 1 (fun a => (shiftedPathPartition μ L c a).toReal) ∧
    ContDiff ℝ 1 (fun a => Real.log (shiftedPathPartition μ L c a).toReal) ∧
    ∀ a : ℝ,
      Integrable (shiftedPathWeight L c a) μ ∧
      Integrable (fun X₁ => c X₁ * shiftedPathWeight L c a X₁) μ ∧
      Integrable (fun X₁ => c X₁ * shiftedPathWeight L c a X₁ /
        (shiftedPathPartition μ L c a).toReal) μ ∧
      let Z := (shiftedPathPartition μ L c a).toReal
      let m := ∫ X₁, c X₁ * shiftedPathWeight L c a X₁ / Z ∂μ
      HasDerivAt (fun b => (shiftedPathPartition μ L c b).toReal)
        (∫ X₁, c X₁ * shiftedPathWeight L c a X₁ ∂μ) a ∧
      HasDerivAt (fun b => Real.log (shiftedPathPartition μ L c b).toReal) m a ∧
      |m| ≤ M ∧
      ∀ X₁ : X,
        Real.exp (-|a| * M) * L X₁ ≤ shiftedPathWeight L c a X₁ ∧
        shiftedPathWeight L c a X₁ ≤ Real.exp (|a| * M) * L X₁ ∧
        HasDerivAt (fun b => shiftedPathWeight L c b X₁)
          (c X₁ * shiftedPathWeight L c a X₁) a ∧
        ContDiff ℝ 1 (fun b => shiftedPathWeight L c b X₁ /
          (shiftedPathPartition μ L c b).toReal) ∧
        HasDerivAt (fun b => shiftedPathWeight L c b X₁ /
          (shiftedPathPartition μ L c b).toReal)
          (shiftedPathWeight L c a X₁ / Z * (c X₁ - m)) a :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZInvariance.shifted_partition_log_density_derivatives_provider μ L c hL hpos hfinite hc M hM
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZInvariance

end
-- FROZEN_ANCHOR_SUFFIX_END
