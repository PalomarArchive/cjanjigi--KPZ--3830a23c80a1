-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KH.PoissonSimplex.Q
import PathLaws.KH.Provider.PoissonSimplex.QZeroZero

@[expose] public section


namespace PathLaws.Poisson

theorem q_zero_zero : q 0 0 = 1 :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.Poisson.q_zero_zero_provider
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.Poisson

end
-- FROZEN_ANCHOR_SUFFIX_END
