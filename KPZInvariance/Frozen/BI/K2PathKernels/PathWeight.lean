module

public import KPZInvariance.Frozen.BI.K1Setting.Setting
public import KPZInvariance.Frozen.BI.K2PathKernels.PathWickWeight
public import KPZInvariance.Frozen.BI.K2PathKernels.MollifiedHeight

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology

namespace KPZInvariance

noncomputable def pathWeight {Ω ι : Type*} [MeasurableSpace Ω] [Encodable ι]
    {P : Measure Ω} (S : Setting P)
    (b : HilbertBasis ι ℝ (Lp ℝ 2 (volume : Measure (ℝ × ℝ))))
    (φ : GaussianAnalysis.RealMollifier) (ε : {a : ℝ // 0 < a})
    (s : ℝ) (T : ℝ≥0) (X : C(Icc (0 : ℝ) (T : ℝ), ℝ)) (ω : Ω) : ℝ :=
  pathWickWeight b S.W φ ε s T X ω *
    Real.exp (mollifiedHeight φ ε (S.B ω) (X ⟨T, T.2, le_rfl⟩))

end KPZInvariance
