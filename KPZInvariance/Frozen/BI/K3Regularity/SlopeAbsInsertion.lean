module

public import GaussianAnalysis.Frozen.BI.A1Mollifier.RealMollifier
public import KPZInvariance.Frozen.BI.K1Setting.Setting
public import KPZInvariance.Frozen.BI.K2PathKernels.MollifiedSlope
public import KPZInvariance.Frozen.BI.K2PathKernels.StandardWienerLaw
public import KPZInvariance.Frozen.BI.K2PathKernels.PolymerDomain
public import KPZInvariance.Frozen.BI.K2PathKernels.PolymerLaw

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace KPZInvariance

noncomputable def slopeAbsInsertion {Ω ι : Type*} [MeasurableSpace Ω] [Encodable ι]
    {P : Measure Ω} (S : Setting P)
    (b : HilbertBasis ι ℝ (Lp ℝ 2 (volume : Measure (ℝ × ℝ))))
    (φ : GaussianAnalysis.RealMollifier) (ε : {a : ℝ // 0 < a})
    (s : ℝ) (T : ℝ≥0) (ν : StandardWienerLaw) (x : ℝ)
    (ω : polymerDomain S b φ ε s T ν x) : ℝ≥0∞ :=
  ∫⁻ X, ENNReal.ofReal |mollifiedSlope φ ε (S.B ω.1) (X ⟨T, T.2, le_rfl⟩)|
    ∂polymerLaw S b φ ε s T ν x ω

end KPZInvariance

end
