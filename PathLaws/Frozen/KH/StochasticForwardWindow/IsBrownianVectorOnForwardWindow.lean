-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.BI.P2TwoSided.IsTwoSidedBrownianReal
public import PathLaws.Frozen.BI.P1VectorFiltration.IsBrownianVectorOn
public import PathLaws.Frozen.KH.StochasticForwardWindow.ForwardBrownianVector
public import PathLaws.Frozen.KH.StochasticForwardWindow.ForwardBrownianFiltration
import PathLaws.KH.Provider.StochasticForwardWindow.IsBrownianVectorOnForwardWindow

@[expose] public section

open MeasureTheory
open ProbabilityTheory
open scoped NNReal

namespace PathLaws.StochasticIntegral

theorem isBrownianVectorOn_forwardWindow
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (B : ι → Ω → C(ℝ, ℝ))
    (hBmeas : ∀ i, Measurable (B i))
    (hB : ∀ i, IsTwoSidedBrownianReal (B i) P)
    (hindep : iIndepFun B P) (x : ℝ) (T : ℝ≥0) :
    IsBrownianVectorOn (forwardBrownianFiltration B x hBmeas) 1 T
      (fun u ω => forwardBrownianVector B x u.1 ω) P :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.StochasticIntegral.isBrownianVectorOn_forwardWindow_provider B hBmeas hB hindep x T
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.StochasticIntegral

end
-- FROZEN_ANCHOR_SUFFIX_END
