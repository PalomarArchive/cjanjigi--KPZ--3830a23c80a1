module

public import KPZInvariance.Frozen.BI.K7APathFunctional.PathDifference
public import GaussianAnalysis.Frozen.BI.A1Mollifier.Covariance
public import Mathlib.Probability.Process.HittingTime

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology

namespace KPZInvariance

noncomputable def supportEntryStop (φ : GaussianAnalysis.RealMollifier)
    (ε : {a : ℝ // 0 < a}) {T : ℝ≥0}
    (p : C(Icc (0 : ℝ) (T : ℝ), ℝ) × C(Icc (0 : ℝ) (T : ℝ), ℝ)) : Iic T :=
  ⟨hittingBtwn (fun u q => pathDifference q.1 q.2 ⟨min u T, min_le_right u T⟩)
    (tsupport (φ.covariance ε)) 0 T p, by
      change hittingBtwn
        (fun u q => pathDifference q.1 q.2 ⟨min u T, min_le_right u T⟩)
        (tsupport (φ.covariance ε)) 0 T p ≤ T
      exact hittingBtwn_le p⟩

end KPZInvariance

end
