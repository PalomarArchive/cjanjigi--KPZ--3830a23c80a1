module

public import KPZErgodicity.Frozen.AppendixB.Lattice

@[expose] public section

namespace KPZErgodicity.AppendixB

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

/-- The measurable lattice action T of `app:stscc`. Inverses are measurable
because every shift is a measurable equivalence; preservation is required below
only for the coordinate generators. -/
structure LatticeAction (d : ℕ) (Ω : Type*) [MeasurableSpace Ω] where
  /-- T_z, a measurable bijection with measurable inverse. -/
  shift : Lattice d → Ω ≃ᵐ Ω
  /-- T_0 is the identity. -/
  shift_zero : ∀ ω, shift 0 ω = ω
  /-- The shifts form an additive group action. -/
  shift_add : ∀ z w ω, shift z (shift w ω) = shift (z + w) ω

end KPZErgodicity.AppendixB

end
