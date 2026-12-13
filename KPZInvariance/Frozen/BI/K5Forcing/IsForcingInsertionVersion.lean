module

public import GaussianAnalysis.Frozen.BI.A1Mollifier.RealMollifier
public import GaussianAnalysis.Frozen.BI.A3JointRepresentative.BasisSeriesRepresentative
public import KPZInvariance.Frozen.BI.K1Setting.Setting
public import KPZInvariance.Frozen.BI.K2PathKernels.PathKernelDerivative
public import KPZInvariance.Frozen.BI.K2PathKernels.StandardWienerLaw
public import KPZInvariance.Frozen.BI.K2PathKernels.PolymerDomain
public import KPZInvariance.Frozen.BI.K2PathKernels.PolymerLaw

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace KPZInvariance

def IsForcingInsertionVersion {Ω ι : Type*}
    [MeasurableSpace Ω] [Encodable ι] {P : Measure Ω} (S : Setting P)
    (b : HilbertBasis ι ℝ (Lp ℝ 2 (volume : Measure (ℝ × ℝ))))
    (φ : GaussianAnalysis.RealMollifier) (ε : {a : ℝ // 0 < a})
    (s : ℝ) (T : ℝ≥0) (ν : StandardWienerLaw) (A : ℝ × Ω → ℝ) : Prop :=
  Measurable A ∧ ∀ x, ∀ᵐ ω ∂P, ω ∈ polymerDomain S b φ ε s T ν x ∧
    ∀ hω : ω ∈ polymerDomain S b φ ε s T ν x,
      Integrable (fun X => GaussianAnalysis.basisSeriesRepresentative b S.W
        (pathKernelDerivative φ ε s T X) ω)
          (polymerLaw S b φ ε s T ν x ⟨ω, hω⟩) ∧
      A (x, ω) = ∫ X, GaussianAnalysis.basisSeriesRepresentative b S.W
        (pathKernelDerivative φ ε s T X) ω
          ∂polymerLaw S b φ ε s T ν x ⟨ω, hω⟩

end KPZInvariance

end
