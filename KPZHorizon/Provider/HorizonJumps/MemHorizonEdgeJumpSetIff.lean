module

public import KPZHorizon.HorizonJumps.EdgeLimits

@[expose] public section

namespace KPZHorizon

/-- H `thm:jumps_every_edge`: left and right increments detect scalar edge jumps. -/
theorem mem_horizon_edge_jumpSet_iff_provider (F : HorizonPath) (x y lam : ℝ) :
    lam ∈ PathLaws.Monotone.jumpSet (horizonEdgePath F x y) ↔
      horizonLeftProfile F lam y - horizonLeftProfile F lam x ≠
        F.1 lam y - F.1 lam x :=
  mem_horizon_edge_jumpSet_iff_impl F x y lam

end KPZHorizon
