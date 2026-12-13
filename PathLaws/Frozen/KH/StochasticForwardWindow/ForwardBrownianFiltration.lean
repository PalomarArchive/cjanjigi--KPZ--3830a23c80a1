module

public import Mathlib.Probability.Process.Filtration
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import PathLaws.Frozen.KH.StochasticForwardWindow.ForwardBrownianVector

@[expose] public section

open MeasureTheory
open scoped NNReal

namespace PathLaws.StochasticIntegral

def forwardBrownianFiltration
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι]
    (B : ι → Ω → C(ℝ, ℝ)) (x : ℝ)
    (hBmeas : ∀ i, Measurable (B i)) : Filtration ℝ≥0 mΩ :=
  Filtration.natural (forwardBrownianVector B x) (fun u => by
    apply Measurable.stronglyMeasurable
    exact (WithLp.measurable_toLp 2 (ι → ℝ)).comp
      (Measurable.of_eval fun i =>
        ((ContinuousMap.measurable_eval ((u : ℝ) + x)).comp (hBmeas i)).sub
          ((ContinuousMap.measurable_eval x).comp (hBmeas i))))

end PathLaws.StochasticIntegral

end
