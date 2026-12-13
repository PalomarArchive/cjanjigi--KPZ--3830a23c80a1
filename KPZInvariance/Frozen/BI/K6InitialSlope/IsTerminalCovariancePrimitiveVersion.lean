module

public import GaussianAnalysis.Frozen.BI.A1Mollifier.RealMollifier
public import GaussianAnalysis.Frozen.BI.A1Mollifier.CovariancePrimitive
public import KPZInvariance.Frozen.BI.K1Setting.Setting
public import KPZInvariance.Frozen.BI.K2PathKernels.StandardWienerLaw
public import KPZInvariance.Frozen.BI.K2PathKernels.PolymerDomain
public import KPZInvariance.Frozen.BI.K2PathKernels.PolymerLaw
public import KPZInvariance.Frozen.BI.K6InitialSlope.TerminalCovariancePrimitiveExpectation

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace KPZInvariance

def IsTerminalCovariancePrimitiveVersion {Ω ι : Type*}
    [MeasurableSpace Ω] [Encodable ι] {P : Measure Ω} (S : Setting P)
    (b : HilbertBasis ι ℝ (Lp ℝ 2 (volume : Measure (ℝ × ℝ))))
    (φ : GaussianAnalysis.RealMollifier) (ε : {a : ℝ // 0 < a})
    (s : ℝ) (T : ℝ≥0) (ν : StandardWienerLaw) (C : (ℝ × ℝ) × Ω → ℝ) : Prop :=
  Measurable C ∧ ∀ x₁ x₂ : ℝ, ∀ᵐ ω ∂P,
    ω ∈ polymerDomain S b φ ε s T ν x₁ ∧
    ω ∈ polymerDomain S b φ ε s T ν x₂ ∧
    ∀ (h₁ : ω ∈ polymerDomain S b φ ε s T ν x₁)
      (h₂ : ω ∈ polymerDomain S b φ ε s T ν x₂),
      ∃ hi : Integrable (fun p => φ.covariancePrimitive ε
        (p.2 ⟨T, T.2, le_rfl⟩ - p.1 ⟨T, T.2, le_rfl⟩))
        ((polymerLaw S b φ ε s T ν x₁ ⟨ω, h₁⟩).prod
          (polymerLaw S b φ ε s T ν x₂ ⟨ω, h₂⟩)),
        C ((x₁, x₂), ω) = terminalCovariancePrimitiveExpectation S b φ ε s T ν
          x₁ x₂ ⟨(⟨ω, h₁, h₂⟩ : {ω : Ω //
            ω ∈ polymerDomain S b φ ε s T ν x₁ ∧
              ω ∈ polymerDomain S b φ ε s T ν x₂}), by exact hi⟩

end KPZInvariance

end
