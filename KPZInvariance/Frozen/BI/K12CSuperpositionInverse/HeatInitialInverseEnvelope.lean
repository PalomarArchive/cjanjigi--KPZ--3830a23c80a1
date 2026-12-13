-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZInvariance.Moments.SuperpositionInverse

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

universe u v

namespace KPZInvariance

theorem heat_initial_inverse_envelope
    (T : ℝ≥0) (hT : (0 : ℝ) < T) (p : ℝ) (hp : 0 < p) :
    Integrable (fun z : ℝ => Real.exp (p ^ 2 * |z| / 2)) (gaussianReal 0 T) ∧
    0 < ∫ z : ℝ, Real.exp (p ^ 2 * |z| / 2) ∂gaussianReal 0 T ∧
    ∀ x : ℝ,
      Integrable (fun y => GreensCDRP.heat T (y - x) *
        Real.exp (p ^ 2 * |y| / 2)) (volume : Measure ℝ) ∧
      (∫ y, GreensCDRP.heat T (y - x) * Real.exp (p ^ 2 * |y| / 2)) ≤
        Real.exp (p ^ 2 * |x| / 2) *
          (∫ z : ℝ, Real.exp (p ^ 2 * |z| / 2) ∂gaussianReal 0 T) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZInvariance.heat_initial_inverse_envelope_provider T hT p hp
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZInvariance

end
-- FROZEN_ANCHOR_SUFFIX_END
