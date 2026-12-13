module

public import PathLaws.Integration.FlooredSimplexInterior

@[expose] public section

open MeasureTheory

namespace PathLaws.FlooredSimplex

/-- H `prelimitint`: the floored simplex density has finite integral. -/
theorem floored_density_integrable_provider (k : ℕ) (N : ℕ+) (m : ℤ) :
    Integrable (flooredDensity k N m) volume :=
  floored_density_integrable_impl k N m

end PathLaws.FlooredSimplex

end
