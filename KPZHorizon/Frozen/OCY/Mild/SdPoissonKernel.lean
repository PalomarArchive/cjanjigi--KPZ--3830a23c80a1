module

public import PathLaws.Frozen.KH.PoissonSimplex.Q

@[expose] public section

namespace KPZHorizon

noncomputable def sdPoissonKernel (n j : ℤ) (t s : ℝ) : ℝ :=
  PathLaws.Poisson.q (n - j) (t - s)

end KPZHorizon

end
