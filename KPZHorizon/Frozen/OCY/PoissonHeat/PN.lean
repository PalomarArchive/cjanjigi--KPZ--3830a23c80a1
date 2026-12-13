module

public import Mathlib.Topology.Instances.PNat
public import PathLaws.Frozen.KH.PoissonSimplex.Q

@[expose] public section

namespace KPZHorizon

noncomputable def pN (N : ℕ+) (t y s x : ℝ) : ℝ :=
  Real.sqrt (N : ℝ) * PathLaws.Poisson.q
    (⌊t * (N : ℝ)⌋ - ⌊s * (N : ℝ)⌋)
    ((t - s) * (N : ℝ) + Real.sqrt (N : ℝ) * (y - x))

end KPZHorizon

end
