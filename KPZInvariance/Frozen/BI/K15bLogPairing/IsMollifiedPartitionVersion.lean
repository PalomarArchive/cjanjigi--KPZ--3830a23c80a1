module

public import KPZInvariance.Frozen.BI.K2PathKernels.PolymerDomain
public import KPZInvariance.Frozen.BI.K2PathKernels.MollifiedPartition
public import KPZInvariance.Frozen.BI.K18MainTheorem.PositiveProfile
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

universe u v

namespace KPZInvariance

def IsMollifiedPartitionVersion {Ω ι : Type*}
    [MeasurableSpace Ω] [Encodable ι] (P : Measure Ω) (S : Setting P)
    (b : HilbertBasis ι ℝ (Lp ℝ 2 (volume : Measure (ℝ × ℝ))))
    (φ : GaussianAnalysis.RealMollifier) (ε : {a : ℝ // 0 < a})
    (s : ℝ) (T : ℝ≥0) (ν : StandardWienerLaw) (V : Ω → PositiveProfile) : Prop :=
  Measurable V ∧ ∀ x : ℝ, ∀ᵐ ω ∂P,
    ω ∈ polymerDomain S b φ ε s T ν x ∧
    (V ω).1 x = (mollifiedPartition S b φ ε s T ν x ω).toReal

end KPZInvariance

end
