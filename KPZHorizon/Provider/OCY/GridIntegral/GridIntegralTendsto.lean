module

public import KPZHorizon.OCY.GridIntegral

@[expose] public section

open MeasureTheory Filter

namespace KPZHorizon

/-- H `lem:int_conv`: the endpoint floor difference gives the grid integral limit. -/
theorem grid_integral_tendsto_provider (k : ℕ) (hk : 0 < k) (s t : ℝ) (hst : s < t) :
    (∀ N : ℕ+, Integrable (gridDensity k N s t) volume) ∧
      Integrable (PathLaws.FlooredSimplex.limitDensity k (t - s)) volume ∧
      Tendsto (fun N : ℕ+ => ∫ v, gridDensity k N s t v) atTop
        (nhds (∫ v, PathLaws.FlooredSimplex.limitDensity k (t - s) v)) :=
by
  exact grid_integral_tendsto_impl k hk s t hst

end KPZHorizon

end
