module

public import GaussianAnalysis.Frozen.BI.A1Mollifier.RealMollifier
public import GaussianAnalysis.Frozen.BI.A1Mollifier.CovariancePrimitive
public import KPZInvariance.Frozen.BI.K1Setting.Setting
public import KPZInvariance.Frozen.BI.K2PathKernels.StandardWienerLaw
public import KPZInvariance.Frozen.BI.K2PathKernels.PolymerLaw
public import KPZInvariance.Frozen.BI.K6InitialSlope.TerminalCovariancePrimitiveDomain

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace KPZInvariance

noncomputable def terminalCovariancePrimitiveExpectation {Ω ι : Type*}
    [MeasurableSpace Ω] [Encodable ι] {P : Measure Ω} (S : Setting P)
    (b : HilbertBasis ι ℝ (Lp ℝ 2 (volume : Measure (ℝ × ℝ))))
    (φ : GaussianAnalysis.RealMollifier) (ε : {a : ℝ // 0 < a})
    (s : ℝ) (T : ℝ≥0) (ν : StandardWienerLaw) (x₁ x₂ : ℝ)
    (ω : TerminalCovariancePrimitiveDomain S b φ ε s T ν x₁ x₂) : ℝ :=
  ∫ p, φ.covariancePrimitive ε
    (p.2 ⟨T, T.2, le_rfl⟩ - p.1 ⟨T, T.2, le_rfl⟩)
    ∂(polymerLaw S b φ ε s T ν x₁ ⟨ω.1.1, ω.1.2.1⟩).prod
      (polymerLaw S b φ ε s T ν x₂ ⟨ω.1.1, ω.1.2.2⟩)

end KPZInvariance

end
