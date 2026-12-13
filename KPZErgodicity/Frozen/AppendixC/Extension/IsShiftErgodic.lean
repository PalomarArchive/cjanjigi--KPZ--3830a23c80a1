module

public import KPZErgodicity.Frozen.AppendixC.Extension.Theta

@[expose] public section

namespace KPZErgodicity.AppendixCExtension

open MeasureTheory Filter
open scoped ENNReal Topology

/-- `pr:bfP3`: group ergodicity, retaining the source's per-time almost-sure scope. -/
def is_shift_ergodic (Q : Measure Gamma) : Prop :=
  ∀ A : Set Gamma, MeasurableSet A →
    (∀ u : ℝ, ∀ᵐ p ∂Q, (theta u p ∈ A ↔ p ∈ A)) → Q A = 0 ∨ Q A = 1

end KPZErgodicity.AppendixCExtension

end
