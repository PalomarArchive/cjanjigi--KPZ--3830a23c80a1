-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZErgodicity.Frozen.AppendixB.GeneratorsPreserve
public import KPZErgodicity.Frozen.AppendixB.IsCocycle
public import KPZErgodicity.Frozen.AppendixB.IsShiftCovariant
public import KPZErgodicity.Frozen.AppendixB.MF
public import KPZErgodicity.Frozen.AppendixB.CellMoment
public import KPZErgodicity.Frozen.AppendixB.ShapeErrorSup
public import KPZErgodicity.Frozen.AppendixB.IntegrableEdges

import KPZErgodicity.AppendixB.Provider.CocycleShape

@[expose] public section

namespace KPZErgodicity.AppendixB

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

/-- Appendix B, `lm:Bus54`: the L^p coordinate moments for some finite p>d
and the L^d cell moment imply sublinear centered cocycle error on growing norm
windows. A single measurable full event works for every positive radius C.
The natural-number sequence includes zero, which does not affect its limit. -/
theorem cocycle_shape {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω] [PolishSpace Ω] [BorelSpace Ω]
    (hd : 0 < d)
    (P : Measure Ω) [IsProbabilityMeasure P] (T : LatticeAction d Ω)
    (hT : generators_preserve P T) (ν : SpatialNorm d)
    (F : Ω → Space d → Space d → ℝ)
    (hF : is_cocycle P F) (hCov : is_shift_covariant P T F)
    (p : ℝ) (hp : (d : ℝ) < p) (k : Lattice d)
    (hEdge : ∀ i, MemLp (edge F i) (ENNReal.ofReal p) P)
    (hCell : cell_moment P F k) :
    ∃ E : Set Ω, MeasurableSet E ∧ P E = 1 ∧
      ∀ ω ∈ E, ∀ C : ℝ≥0, 0 < C →
        Tendsto (fun n : ℕ => (n : ℝ≥0∞)⁻¹ *
          shapeErrorSup ν F (mF P T F (integrable_edges P F hp hEdge) ω) ω
            (C * (n : ℝ≥0))) atTop (𝓝 0) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZErgodicity.AppendixB.cocycle_shape_provider hd P T hT ν F hF hCov p hp k hEdge hCell
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZErgodicity.AppendixB

end
-- FROZEN_ANCHOR_SUFFIX_END
