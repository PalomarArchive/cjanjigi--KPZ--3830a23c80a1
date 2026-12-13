-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KH.Queues.PositiveTemperature
public import PathLaws.Frozen.KH.Queues.PinnedPath
public import PathLaws.Frozen.KH.Queues.IsD
public import PathLaws.Frozen.KH.Queues.IsDIterate
public import PathLaws.Frozen.KH.Intertwining.IsResidualChain
public import PathLaws.Frozen.KH.Intertwining.PathTail
public import PathLaws.Frozen.KH.Queues.PinnedPathCoeFun
public import PathLaws.Queues.Intertwining

@[expose] public section

namespace PathLaws.Queues

theorem d_iterate_extended_intertwining (n : ℕ) (hn : 2 ≤ n)
    (B Y : Fin n → PinnedPath) (β : PositiveTemperature) (hB : is_residual_chain β B Y)
    (k : Fin n) (hk : 1 ≤ k.1) (D : Fin k.1 → PinnedPath)
    (hD : ∀ i : Fin k.1,
      is_d β (B (Fin.castLE (Nat.le_of_lt k.2) i))
        (Y (Fin.castLE (Nat.le_of_lt k.2) i)) (D i))
    (tail lhs rhs : PinnedPath)
    (htail : is_d_iterate β (n - k.1) (Fin.cons (B k) (pathTail Y k)) tail)
    (hlhs : is_d_iterate β n
      (Fin.cons (B ⟨0, Nat.lt_of_lt_of_le (by decide : 0 < 2) hn⟩) Y) lhs)
    (hrhs : is_d_iterate β k.1 (Fin.snoc D tail) rhs) :
    lhs = rhs :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.Queues.d_iterate_extended_intertwining_provider n hn B Y β hB k hk D hD tail lhs rhs htail hlhs hrhs
-- FROZEN_ANCHOR_PROOF_END

-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.Queues

end

-- FROZEN_ANCHOR_SUFFIX_END
