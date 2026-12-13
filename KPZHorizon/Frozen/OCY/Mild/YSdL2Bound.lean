-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZHorizon.Frozen.OCY.Mild.YSd
public import PathLaws.Frozen.BI.P2TwoSided.IsTwoSidedBrownianReal
public import PathLaws.Frozen.KH.PoissonSimplex.Q
import KPZHorizon.Provider.OCY.Mild.YSdL2Bound

@[expose] public section

open PathLaws.Polymer.SemiDiscrete
open MeasureTheory ProbabilityTheory PathLaws

namespace KPZHorizon

theorem ySd_l2_bound {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (B : ℤ → Ω → C(ℝ, ℝ)) (hBmeas : ∀ r, Measurable (B r))
    (hB : ∀ r, IsTwoSidedBrownianReal (B r) P) (hindep : iIndepFun B P)
    (γ : InverseTemperature) (mn : LevelInterval) (xy : OrderedEndpoints) :
    MemLp (fun ω => ySd (fun r => B r ω) γ mn xy) 2 P ∧
    Integrable (fun ω => ySd (fun r => B r ω) γ mn xy ^ 2) P ∧
    Real.sqrt (∫ ω, ySd (fun r => B r ω) γ mn xy ^ 2 ∂P) ≤
      Real.exp (γ.1 ^ 2 * (xy.1.2 - xy.1.1) / 2) *
        PathLaws.Poisson.q (mn.1.2 - mn.1.1) (xy.1.2 - xy.1.1) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZHorizon.ySd_l2_bound_provider P B hBmeas hB hindep γ mn xy
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZHorizon

end
-- FROZEN_ANCHOR_SUFFIX_END
