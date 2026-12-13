-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZInvariance.Cancellation.ErrorAux

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

universe u v

namespace KPZInvariance

theorem preMeetingOccupation_real_formula (φ : GaussianAnalysis.RealMollifier)
    (ε : {a : ℝ // 0 < a}) {T : ℝ≥0} (n : ℕ)
    (p : C(Icc (0 : ℝ) (T : ℝ), ℝ) × C(Icc (0 : ℝ) (T : ℝ), ℝ)) :
    Integrable (fun v : Iic T => (φ.covariance ε (pathDifference p.1 p.2 v)) ^ n)
      ((PathLaws.occupationTimeMeasure T).restrict
        (Ioc (supportEntryStop φ ε p) (firstMeetingStop p))) ∧
    preMeetingOccupation φ ε n p ≠ ∞ ∧
    (preMeetingOccupation φ ε n p).toReal =
      ∫ v : Iic T in Ioc (supportEntryStop φ ε p) (firstMeetingStop p),
        (φ.covariance ε (pathDifference p.1 p.2 v)) ^ n
          ∂PathLaws.occupationTimeMeasure T :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZInvariance.preMeetingOccupation_real_formula_provider φ ε n p
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZInvariance

end
-- FROZEN_ANCHOR_SUFFIX_END
