-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZHorizon.Frozen.Horizon.HorizonLeftProfile
public import PathLaws.Frozen.KH.MeasurableJumpSet.JumpSet
public import KPZHorizon.Frozen.HorizonJumps.HorizonEdgePath
import KPZHorizon.Provider.HorizonJumps.MemHorizonEdgeJumpSetIff

@[expose] public section

open MeasureTheory

namespace KPZHorizon

theorem mem_horizon_edge_jumpSet_iff (F : HorizonPath) (x y lam : ℝ) :
    lam ∈ PathLaws.Monotone.jumpSet (horizonEdgePath F x y) ↔
      horizonLeftProfile F lam y - horizonLeftProfile F lam x ≠
        F.1 lam y - F.1 lam x :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZHorizon.mem_horizon_edge_jumpSet_iff_provider F x y lam
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZHorizon

end
-- FROZEN_ANCHOR_SUFFIX_END
