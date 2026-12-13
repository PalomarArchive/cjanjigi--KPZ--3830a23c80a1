module

public import Mathlib.Probability.Distributions.Poisson.Basic
public import PathLaws.Frozen.KH.PoissonSimplex.PoissonDomain

@[expose] public section


namespace PathLaws.Poisson

noncomputable def q (n : ℤ) (y : ℝ) : ℝ := by
  classical
  exact if h : poisson_domain n y then
    (ProbabilityTheory.poissonMeasure (⟨y, h.2⟩ : NNReal)).real {n.toNat}
  else 0

end PathLaws.Poisson

end
