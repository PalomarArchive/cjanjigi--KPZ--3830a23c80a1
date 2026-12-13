module

public import KPZErgodicity.Frozen.AppendixC.Extension.StateShift

@[expose] public section

namespace KPZErgodicity.AppendixCExtension

open MeasureTheory Filter
open scoped ENNReal Topology

/-- `subsec:ergodic`: state-path group ergodicity, with one null set per fixed shift. -/
def is_state_shift_ergodic (Q : Measure (ℝ → State)) : Prop :=
  ∀ A : Set (ℝ → State), MeasurableSet A →
    (∀ u : ℝ, ∀ᵐ x ∂Q, (stateShift u x ∈ A ↔ x ∈ A)) → Q A = 0 ∨ Q A = 1

end KPZErgodicity.AppendixCExtension

end
