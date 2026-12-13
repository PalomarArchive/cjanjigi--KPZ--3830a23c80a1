module

public import PathLaws.StochasticIntegral.ForwardWindow

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace PathLaws.StochasticIntegral

/-- The forward increments of independent two-sided Brownian paths form a
standard Brownian vector in their natural filtration; H, Lemma Yrep, KH-E37. -/
theorem isBrownianVectorOn_forwardWindow_provider
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (B : ι → Ω → C(ℝ, ℝ))
    (hBmeas : ∀ i, Measurable (B i))
    (hB : ∀ i, IsTwoSidedBrownianReal (B i) P)
    (hindep : iIndepFun B P) (x : ℝ) (T : ℝ≥0) :
    IsBrownianVectorOn (forwardBrownianFiltration B x hBmeas) 1 T
      (fun u ω => forwardBrownianVector B x u.1 ω) P :=
  forwardWindow_brownian B hBmeas hB hindep x T

end PathLaws.StochasticIntegral

end
