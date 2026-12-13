module

public import KPZInvariance.Frozen.BI.K2PathKernels.PathKernel
public import GaussianAnalysis.Frozen.BI.A3JointRepresentative.BasisSeriesRepresentative
public import GaussianAnalysis.Frozen.BI.A5Wick.WickExp
public import GreensCDRP.Noise.SpaceTimeNoise

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology

namespace KPZInvariance

noncomputable def pathWickWeight {Ω ι : Type*} [Encodable ι]
    (b : HilbertBasis ι ℝ (Lp ℝ 2 (volume : Measure (ℝ × ℝ))))
    (W : GreensCDRP.SpaceTimeNoise Ω) (φ : GaussianAnalysis.RealMollifier)
    (ε : {a : ℝ // 0 < a}) (s : ℝ) (T : ℝ≥0)
    (X : C(Icc (0 : ℝ) (T : ℝ), ℝ)) (ω : Ω) : ℝ :=
  GaussianAnalysis.wickExp (GaussianAnalysis.basisSeriesRepresentative b W)
    (pathKernel φ ε s T X) ω

end KPZInvariance
