-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZErgodicity.Frozen.AppendixB.Edge

import KPZErgodicity.AppendixB.Provider.IntegrableEdges

@[expose] public section

namespace KPZErgodicity.AppendixB

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

/-- The coordinate moment premise of `sup b` implies the integrability needed
to evaluate m(F). This routine domain check also covers the empty dimension. -/
theorem integrable_edges {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Ω → Space d → Space d → ℝ) {p : ℝ} (hp : (d : ℝ) < p)
    (hEdge : ∀ i, MemLp (edge F i) (ENNReal.ofReal p) P) :
    ∀ i, Integrable (edge F i) P :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZErgodicity.AppendixB.integrable_edges_provider P F hp hEdge
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZErgodicity.AppendixB

end
-- FROZEN_ANCHOR_SUFFIX_END
