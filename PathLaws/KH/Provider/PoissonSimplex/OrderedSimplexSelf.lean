module

public import PathLaws.Frozen.KH.PoissonSimplex.OrderedSimplex

@[expose] public section

namespace PathLaws.Simplex

/-- H, definition of `Delta_k` preceding `lem:q2prod`: equal endpoints leave no
strictly ordered tuples, including in dimension zero. -/
theorem orderedSimplex_self_provider (k : ℕ) (x : ℝ) : orderedSimplex k x x = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro v hv
  -- Strict ordering forces the first endpoint to be smaller than the last.
  have hend := hv (show (0 : Fin (k + 2)) < Fin.last (k + 1) by
    exact Nat.zero_lt_succ k)
  simp [withEndpoints] at hend

end PathLaws.Simplex

end
