module

public import KPZErgodicity.Frozen.AppendixC.Extension.IsInvariantInitial
public import KPZErgodicity.Frozen.AppendixC.Extension.ForwardStateLaw
public import KPZErgodicity.Frozen.AppendixC.Extension.IsStateShiftErgodic

@[expose] public section

namespace KPZErgodicity.AppendixCExtension

open MeasureTheory Filter
open scoped ENNReal Topology

/-- `subsec:ergodic`: ergodicity of the stationary Markov state-path law. -/
def is_ergodic_initial {Ω : Type*} [MeasurableSpace Ω] (M : SHEModel Ω) (P : Measure State) : Prop :=
  is_invariant_initial M P ∧ ∃ Q : Measure (ℝ → State), IsProbabilityMeasure Q ∧
    (∀ u : ℝ, Measure.map (stateShift u) Q = Q) ∧
    Measure.map (fun x : ℝ → State => fun t : Set.Ici (0 : ℝ) => x t) Q = forwardStateLaw M P ∧
    is_state_shift_ergodic Q

end KPZErgodicity.AppendixCExtension

end
