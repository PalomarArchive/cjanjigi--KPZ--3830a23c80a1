module

public import GaussianAnalysis.Frozen.BI.A1Mollifier.RealMollifier
public import KPZInvariance.Frozen.BI.K1Setting.Setting
public import KPZInvariance.Frozen.BI.K2PathKernels.StandardWienerLaw
public import KPZInvariance.Frozen.BI.K2PathKernels.PolymerDomain
public import KPZInvariance.Frozen.BI.K2PathKernels.PolymerLaw
public import KPZInvariance.Frozen.BI.K5Forcing.ForcingCovarianceIntegral

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace KPZInvariance

def IsForcingCovarianceInsertionVersion {Ω ι : Type*}
    [MeasurableSpace Ω] [Encodable ι] {P : Measure Ω} (S : Setting P)
    (b : HilbertBasis ι ℝ (Lp ℝ 2 (volume : Measure (ℝ × ℝ))))
    (φ : GaussianAnalysis.RealMollifier) (ε : {a : ℝ // 0 < a})
    (s : ℝ) (T : ℝ≥0) (ν : StandardWienerLaw) (B : (ℝ × ℝ) × Ω → ℝ) : Prop :=
  Measurable B ∧ ∀ x₁ x₂, ∀ᵐ ω ∂P,
    ω ∈ polymerDomain S b φ ε s T ν x₁ ∧
    ω ∈ polymerDomain S b φ ε s T ν x₂ ∧
    ∀ (h₁ : ω ∈ polymerDomain S b φ ε s T ν x₁)
      (h₂ : ω ∈ polymerDomain S b φ ε s T ν x₂),
      Integrable (fun q => forcingCovarianceIntegral φ ε T q.1 q.2)
        ((polymerLaw S b φ ε s T ν x₁ ⟨ω, h₁⟩).prod
          (polymerLaw S b φ ε s T ν x₂ ⟨ω, h₂⟩)) ∧
      B ((x₁, x₂), ω) = ∫ q, forcingCovarianceIntegral φ ε T q.1 q.2
        ∂((polymerLaw S b φ ε s T ν x₁ ⟨ω, h₁⟩).prod
          (polymerLaw S b φ ε s T ν x₂ ⟨ω, h₂⟩))

end KPZInvariance

end
