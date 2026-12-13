module

public import KPZInvariance.Frozen.BI.K8FirstMeeting.PairOnNNReal
public import KPZInvariance.Frozen.BI.K8FirstMeeting.SupportEntryStop
public import KPZInvariance.Frozen.BI.K8FirstMeeting.FirstMeetingStop
public import KPZInvariance.Cancellation.PathFunctional
public import PathLaws.Brownian.FirstMeetingSwap
public import GaussianAnalysis.Mollifier.Real

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology

namespace KPZInvariance




/-- Since Rε(0) > 0, support entry precedes meeting for every continuous
pair, including a pair starting in the support; [BI-4.1]. -/
theorem supportEntryStop_le_firstMeetingStop_provider (φ : GaussianAnalysis.RealMollifier)
    (ε : {a : ℝ // 0 < a}) {T : ℝ≥0}
    (p : C(Icc (0 : ℝ) (T : ℝ), ℝ) × C(Icc (0 : ℝ) (T : ℝ), ℝ)) :
    supportEntryStop φ ε p ≤ firstMeetingStop p := by
  change hittingBtwn
    (fun u q => pathDifference q.1 q.2 ⟨min u T, min_le_right u T⟩)
    (tsupport (φ.covariance ε)) 0 T p ≤
    hittingBtwn
      (fun u q => pathDifference q.1 q.2 ⟨min u T, min_le_right u T⟩) {0} 0 T p
  apply hittingBtwn_anti
  intro z hz
  rw [mem_singleton_iff.mp hz]
  exact subset_closure (φ.covariance_properties_provider ε).2.2.2.2.2.2.ne'

end KPZInvariance

end
