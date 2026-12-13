module

public import GaussianAnalysis.Frozen.BI.A1Mollifier.RealMollifier
public import KPZInvariance.Frozen.BI.K1Setting.Setting
public import KPZInvariance.Frozen.BI.K2PathKernels.MollifiedSlope
public import KPZInvariance.Frozen.BI.K2PathKernels.StandardWienerLaw
public import KPZInvariance.Frozen.BI.K2PathKernels.PolymerDomain
public import KPZInvariance.Frozen.BI.K2PathKernels.PolymerLaw
public import KPZInvariance.Frozen.BI.K6InitialSlope.InitialSlopeInsertion

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace KPZInvariance

def IsInitialSlopeInsertionVersion {Ω ι : Type*}
    [MeasurableSpace Ω] [Encodable ι] {P : Measure Ω} (S : Setting P)
    (b : HilbertBasis ι ℝ (Lp ℝ 2 (volume : Measure (ℝ × ℝ))))
    (φ : GaussianAnalysis.RealMollifier) (ε : {a : ℝ // 0 < a})
    (s : ℝ) (T : ℝ≥0) (ν : StandardWienerLaw) (U : ℝ × Ω → ℝ) : Prop :=
  Measurable U ∧ ∀ x : ℝ, ∀ᵐ ω ∂P, ω ∈ polymerDomain S b φ ε s T ν x ∧
    ∀ hω : ω ∈ polymerDomain S b φ ε s T ν x,
      ∃ hi : Integrable (fun X => mollifiedSlope φ ε (S.B ω) (X ⟨T, T.2, le_rfl⟩))
        (polymerLaw S b φ ε s T ν x ⟨ω, hω⟩),
        U (x, ω) = initialSlopeInsertion S b φ ε s T ν x
          ⟨(⟨ω, hω⟩ : polymerDomain S b φ ε s T ν x), by exact hi⟩

end KPZInvariance

end
