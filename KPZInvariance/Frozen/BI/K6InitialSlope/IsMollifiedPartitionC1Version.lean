module

public import GaussianAnalysis.Frozen.BI.A1Mollifier.RealMollifier
public import KPZInvariance.Frozen.BI.K1Setting.Setting
public import KPZInvariance.Frozen.BI.K2PathKernels.StandardWienerLaw
public import KPZInvariance.Frozen.BI.K2PathKernels.MollifiedPartition
public import KPZInvariance.Frozen.BI.K2PathKernels.PolymerDomain
public import KPZInvariance.Frozen.BI.K18MainTheorem.PositiveProfile
public import Mathlib.Analysis.Calculus.ContDiff.Basic

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace KPZInvariance

def IsMollifiedPartitionC1Version {Ω ι : Type*}
    [MeasurableSpace Ω] [Encodable ι] {P : Measure Ω} (S : Setting P)
    (b : HilbertBasis ι ℝ (Lp ℝ 2 (volume : Measure (ℝ × ℝ))))
    (φ : GaussianAnalysis.RealMollifier) (ε : {a : ℝ // 0 < a})
    (s : ℝ) (T : ℝ≥0) (ν : StandardWienerLaw) (Z : Ω → PositiveProfile) : Prop :=
  Measurable Z ∧ (∀ ω, ContDiff ℝ 1 (Z ω).1) ∧
    ∀ x : ℝ, ∀ᵐ ω ∂P, ω ∈ polymerDomain S b φ ε s T ν x ∧
      (Z ω).1 x = (mollifiedPartition S b φ ε s T ν x ω).toReal

end KPZInvariance

end
