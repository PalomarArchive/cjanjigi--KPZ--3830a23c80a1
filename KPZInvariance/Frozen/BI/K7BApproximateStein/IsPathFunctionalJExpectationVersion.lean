module

public import KPZInvariance.Frozen.BI.K1Setting.Setting
public import KPZInvariance.Frozen.BI.K2PathKernels.StandardWienerLaw
public import KPZInvariance.Frozen.BI.K2PathKernels.PolymerDomain
public import KPZInvariance.Frozen.BI.K2PathKernels.PolymerLaw
public import KPZInvariance.Frozen.BI.K7APathFunctional.PathDifference
public import KPZInvariance.Frozen.BI.K7APathFunctional.PathFunctionalJ

@[expose] public section

open MeasureTheory Set
open scoped NNReal ENNReal Topology

namespace KPZInvariance

def IsPathFunctionalJExpectationVersion {Ω ι : Type*}
    [MeasurableSpace Ω] [Encodable ι] {P : Measure Ω} (S : Setting P)
    (b : HilbertBasis ι ℝ (Lp ℝ 2 (volume : Measure (ℝ × ℝ))))
    (φ : GaussianAnalysis.RealMollifier) (ε : {a : ℝ // 0 < a})
    (s : ℝ) (T : ℝ≥0) (ν : StandardWienerLaw) (E : (ℝ × ℝ) × Ω → ℝ) : Prop :=
  Measurable E ∧ ∀ x₁ x₂ : ℝ, ∀ᵐ ω ∂P,
    ω ∈ polymerDomain S b φ ε s T ν x₁ ∧
    ω ∈ polymerDomain S b φ ε s T ν x₂ ∧
    ∀ (h₁ : ω ∈ polymerDomain S b φ ε s T ν x₁)
      (h₂ : ω ∈ polymerDomain S b φ ε s T ν x₂),
      Integrable (fun q => pathFunctionalJ φ ε (pathDifference q.1 q.2)
        ⟨0, T.2⟩ ⟨⟨T, le_rfl⟩, T.2⟩)
        ((polymerLaw S b φ ε s T ν x₁ ⟨ω, h₁⟩).prod
          (polymerLaw S b φ ε s T ν x₂ ⟨ω, h₂⟩)) ∧
      E ((x₁, x₂), ω) = ∫ q,
        pathFunctionalJ φ ε (pathDifference q.1 q.2) ⟨0, T.2⟩ ⟨⟨T, le_rfl⟩, T.2⟩
        ∂((polymerLaw S b φ ε s T ν x₁ ⟨ω, h₁⟩).prod
          (polymerLaw S b φ ε s T ν x₂ ⟨ω, h₂⟩))

end KPZInvariance

end
