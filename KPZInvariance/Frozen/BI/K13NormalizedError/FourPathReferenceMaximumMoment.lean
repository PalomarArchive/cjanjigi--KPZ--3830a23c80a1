-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZInvariance.Cancellation.ErrorAux

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

universe u v

namespace KPZInvariance

theorem fourPath_reference_maximum_moment (T : ℝ≥0) (hT : 0 < T)
    (b p : ℝ) (hb : 0 < b) (hp : 0 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ν : StandardWienerLaw) (x : EuclideanSpace ℝ (Fin 4)),
      let μ := Measure.pi (fun _ : Fin 4 => ν.1.toMeasure)
      MemLp (fun w => Real.exp (b * PathLaws.pathL1Max T (fun i => x i) w)) (ENNReal.ofReal p) μ ∧
      eLpNorm (fun w => Real.exp (b * PathLaws.pathL1Max T (fun i => x i) w))
        (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (C * Real.exp (b * ∑ i, |x i|)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZInvariance.fourPath_reference_maximum_moment_provider T hT b p hb hp
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZInvariance

end
-- FROZEN_ANCHOR_SUFFIX_END
