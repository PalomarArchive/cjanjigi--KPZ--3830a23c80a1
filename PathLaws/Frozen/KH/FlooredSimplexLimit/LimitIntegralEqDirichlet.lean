-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Topology.Instances.PNat
public import PathLaws.Frozen.KH.FlooredSimplexLimit.LimitDensity
public import PathLaws.Frozen.KH.PoissonSimplex.DirichletWeight
public import PathLaws.Frozen.KH.PoissonSimplex.SimplexMeasure
import PathLaws.KH.Provider.FlooredSimplexLimit.LimitIntegralEqDirichlet

@[expose] public section

open MeasureTheory Filter

namespace PathLaws.FlooredSimplex

theorem limit_integral_eq_dirichlet (k : ℕ) (L : ℝ) (hL : 0 < L) :
    Integrable (limitDensity k L) volume ∧
      Integrable (PathLaws.Simplex.dirichletWeight k 0 L (fun _ => (1 : ℝ) / 2))
        (PathLaws.Simplex.simplexMeasure k 0 L) ∧
      (∫ v, limitDensity k L v) =
        ∫ v, PathLaws.Simplex.dirichletWeight k 0 L (fun _ => (1 : ℝ) / 2) v
          ∂PathLaws.Simplex.simplexMeasure k 0 L :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.FlooredSimplex.limit_integral_eq_dirichlet_provider k L hL
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.FlooredSimplex

end
-- FROZEN_ANCHOR_SUFFIX_END
