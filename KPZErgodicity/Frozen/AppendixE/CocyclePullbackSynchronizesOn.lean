module

public import KPZErgodicity.Frozen.AppendixE.Cocycle

@[expose] public section

namespace KPZErgodicity.AppendixE

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

/-- `sync-aux`: pullback synchronization on one common rectangle `C₀ × Ω₀`.
Its measurability and full-measure conditions are supplied separately in `syn=>uniq`. -/
def Cocycle.pullback_synchronizes_on
    {Ω : Type*} {X : Type*} [mΩ : MeasurableSpace Ω] [MetricSpace X] [MeasurableSpace X]
    {𝔓 : MeasureTheory.Measure Ω} {B : KPZErgodicity.AppendixE.WhiteNoiseBase 𝔓}
    (D : Cocycle (X := X) B)
    (T : Set ℝ≥0) (C₀ : Set X) (Ω₀ : Set Ω)
    (f : Ω → X) : Prop :=
  ∀ x ∈ C₀, ∀ ω ∈ Ω₀,
    Tendsto (fun t : ℝ≥0 => dist (D.phi t (B.theta (-(t : ℝ)) ω) x) (f ω))
      (atTop ⊓ 𝓟 T) (nhds 0)

end KPZErgodicity.AppendixE

end
