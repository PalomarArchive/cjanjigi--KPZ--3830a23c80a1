-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.BI.P2TwoSided.IsTwoSidedBrownianReal
public import PathLaws.Frozen.KH.Queues.PositiveTemperature
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import KPZHorizon.Provider.SHE.InitialData.SheBrownianInitialMoments

@[expose] public section

open MeasureTheory
open ProbabilityTheory

namespace KPZHorizon

theorem she_brownian_initial_moments {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (B : Ω → C(ℝ, ℝ))
    (hB : PathLaws.IsTwoSidedBrownianReal B P)
    (β : PathLaws.Queues.PositiveTemperature) (lam p : ℝ) (hp : 0 < p) (x : ℝ) :
    Integrable (fun ω => Real.exp (p * β.1 * (B ω x + lam * x))) P ∧
      (∫ ω, Real.exp (p * β.1 * (B ω x + lam * x)) ∂P) =
        Real.exp (p * β.1 * lam * x + (p * β.1) ^ 2 * |x| / 2) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZHorizon.she_brownian_initial_moments_provider P B hB β lam p hp x
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZHorizon

end
-- FROZEN_ANCHOR_SUFFIX_END
