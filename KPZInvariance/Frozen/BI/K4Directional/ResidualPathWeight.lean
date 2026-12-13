module

public import GaussianAnalysis.Frozen.BI.A1Mollifier.RealMollifier
public import GaussianAnalysis.Frozen.BI.A3JointRepresentative.BasisSeriesRepresentative
public import KPZInvariance.Frozen.BI.K2PathKernels.PathKernel
public import KPZInvariance.Frozen.BI.K4Directional.PolymerGaussianSpace
public import KPZInvariance.Frozen.BI.K4Directional.PolymerLogKernel

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace KPZInvariance

noncomputable def residualPathWeight {ι : Type*} [Encodable ι]
    (b : HilbertBasis ι ℝ PolymerGaussianSpace)
    (φ : GaussianAnalysis.RealMollifier) (ε : {a : ℝ // 0 < a})
    (s : ℝ) (T : ℝ≥0) (X : C(Icc (0 : ℝ) (T : ℝ), ℝ))
    (ρ : (PolymerGaussianSpace → ℝ) × Unit) : ℝ :=
  Real.exp (GaussianAnalysis.basisSeriesRepresentative b
    (fun h r => r.1 h) (polymerLogKernel φ ε s T X) ρ -
      ‖pathKernel φ ε s T X‖ ^ 2 / 2)

end KPZInvariance

end
