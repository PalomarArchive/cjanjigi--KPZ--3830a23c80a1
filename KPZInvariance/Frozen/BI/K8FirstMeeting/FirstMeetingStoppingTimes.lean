-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZInvariance.Cancellation.FirstMeetingAux

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology

namespace KPZInvariance

theorem firstMeeting_stoppingTimes (φ : GaussianAnalysis.RealMollifier)
    (ε : {a : ℝ // 0 < a}) (T : ℝ≥0) (x : Fin 2 → ℝ) :
    IsStoppingTime (PathLaws.brownianVectorNaturalFiltration (ι := Fin 2))
      (fun w => ((supportEntryStop φ ε
        (pairOnReal (PathLaws.translatedVectorPathOn T x w))).1 : WithTop ℝ≥0)) ∧
    IsStoppingTime (PathLaws.brownianVectorNaturalFiltration (ι := Fin 2))
      (fun w => ((firstMeetingStop
        (pairOnReal (PathLaws.translatedVectorPathOn T x w))).1 : WithTop ℝ≥0)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZInvariance.firstMeeting_stoppingTimes_provider φ ε T x
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZInvariance

end
-- FROZEN_ANCHOR_SUFFIX_END
