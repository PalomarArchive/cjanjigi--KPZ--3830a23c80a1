module

public import KPZInvariance.Frozen.BI.K2PathKernels.PathWickWeight
public import KPZInvariance.Frozen.BI.K2PathKernels.StandardWienerLaw
public import PathLaws.Frozen.Assumptions.BrownianBridgeLaw

@[expose] public section

open MeasureTheory ProbabilityTheory Set InnerProductSpace
open scoped NNReal ENNReal Topology

namespace KPZInvariance

noncomputable def bridgePartition {Ω ι : Type*} [Encodable ι]
    (b : HilbertBasis ι ℝ (Lp ℝ 2 (volume : Measure (ℝ × ℝ))))
    (W : GreensCDRP.SpaceTimeNoise Ω) (φ : GaussianAnalysis.RealMollifier)
    (ε : {a : ℝ // 0 < a}) (s : ℝ) (T : ℝ≥0) (hT : (0 : ℝ) < T)
    (ν : StandardWienerLaw) (x y : ℝ) (ω : Ω) : ℝ≥0∞ :=
  ∫⁻ X, ENNReal.ofReal (pathWickWeight b W φ ε s T X ω)
    ∂(PathLaws.brownianBridgeLaw hT x y ν.1 : Measure C(Icc (0 : ℝ) (T : ℝ), ℝ))

end KPZInvariance
