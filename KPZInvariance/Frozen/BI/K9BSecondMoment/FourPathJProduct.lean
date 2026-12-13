module

public import KPZInvariance.Frozen.BI.K8FirstMeeting.PreMeetingJ

@[expose] public section

open Set
open scoped NNReal ENNReal Topology

namespace KPZInvariance

noncomputable def fourPathJProduct (φ : GaussianAnalysis.RealMollifier)
    (ε : {a : ℝ // 0 < a}) {T : ℝ≥0}
    (X : Fin 4 → C(Icc (0 : ℝ) (T : ℝ), ℝ)) : ℝ :=
  preMeetingJ φ ε (X 0, X 1) * preMeetingJ φ ε (X 2, X 3)

end KPZInvariance

end
