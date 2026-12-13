module

public import KPZErgodicity.Frozen.AppendixB.Space

@[expose] public section

namespace KPZErgodicity.AppendixB

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

/-- The measurable, additive real-endpoint cocycle F in `app:stscc`.
All endpoint triples satisfy additivity on the same measurable full event. -/
def is_cocycle {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (F : Ω → Space d → Space d → ℝ) : Prop :=
  Measurable (fun q : Ω × Space d × Space d => F q.1 q.2.1 q.2.2) ∧
    ∃ E : Set Ω, MeasurableSet E ∧ P E = 1 ∧
      ∀ ω ∈ E, ∀ x y z, F ω x y + F ω y z = F ω x z

end KPZErgodicity.AppendixB

end
