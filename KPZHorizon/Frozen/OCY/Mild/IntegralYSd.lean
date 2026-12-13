-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZHorizon.Frozen.OCY.Mild.YSd
public import PathLaws.Frozen.BI.P2TwoSided.IsTwoSidedBrownianReal
public import PathLaws.Frozen.KH.PoissonSimplex.Q
import KPZHorizon.Provider.OCY.Mild.IntegralYSd

@[expose] public section

open PathLaws.Polymer.SemiDiscrete
open MeasureTheory ProbabilityTheory PathLaws

namespace KPZHorizon

theorem integral_ySd {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (B : ℤ → Ω → C(ℝ, ℝ)) (hBmeas : ∀ r, Measurable (B r))
    (hB : ∀ r, IsTwoSidedBrownianReal (B r) P) (hindep : iIndepFun B P)
    (γ : InverseTemperature) (mn : LevelInterval) (xy : OrderedEndpoints) :
    Integrable (fun ω => ySd (fun r => B r ω) γ mn xy) P ∧
    (∫ ω, ySd (fun r => B r ω) γ mn xy ∂P) =
      PathLaws.Poisson.q (mn.1.2 - mn.1.1) (xy.1.2 - xy.1.1) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZHorizon.integral_ySd_provider P B hBmeas hB hindep γ mn xy
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZHorizon

end
-- FROZEN_ANCHOR_SUFFIX_END
