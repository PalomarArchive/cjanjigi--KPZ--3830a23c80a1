-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KH.PoissonSimplex.OrderedSimplex
import PathLaws.KH.Provider.PoissonSimplex.OrderedSimplexSelf

@[expose] public section


namespace PathLaws.Simplex

theorem orderedSimplex_self (k : ℕ) (x : ℝ) : orderedSimplex k x x = ∅ :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.Simplex.orderedSimplex_self_provider k x
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.Simplex

end
-- FROZEN_ANCHOR_SUFFIX_END
