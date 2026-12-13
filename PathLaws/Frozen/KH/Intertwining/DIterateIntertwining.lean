-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KH.Queues.PositiveTemperature
public import PathLaws.Frozen.KH.Queues.PinnedPath
public import PathLaws.Frozen.KH.Queues.IsD
public import PathLaws.Frozen.KH.Queues.IsDIterate
public import PathLaws.Frozen.KH.Intertwining.IsResidualChain
public import PathLaws.Frozen.KH.Queues.PinnedPathCoeFun
public import PathLaws.Queues.Intertwining

@[expose] public section

namespace PathLaws.Queues

theorem d_iterate_intertwining (n : ℕ) (hn : 2 ≤ n)
    (B Y D : Fin n → PinnedPath) (β : PositiveTemperature) (hB : is_residual_chain β B Y)
    (hD : ∀ i : Fin n, is_d β (B i) (Y i) (D i)) (lhs rhs : PinnedPath)
    (hlhs : is_d_iterate β n
      (Fin.cons (B ⟨0, Nat.lt_of_lt_of_le (by decide : 0 < 2) hn⟩) Y) lhs)
    (hrhs : is_d_iterate β (n - 1)
      (D ∘ Fin.cast (Nat.sub_add_cancel (Nat.le_trans (by decide : 1 ≤ 2) hn))) rhs) :
    lhs = rhs :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.Queues.d_iterate_intertwining_provider n hn B Y D β hB hD lhs rhs hlhs hrhs
-- FROZEN_ANCHOR_PROOF_END

-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.Queues

end

-- FROZEN_ANCHOR_SUFFIX_END
