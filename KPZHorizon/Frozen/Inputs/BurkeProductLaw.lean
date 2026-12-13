-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KH.BrownianTools.IsTwoSidedBrownianWithDrift
public import PathLaws.Frozen.KH.Queues.PositiveTemperature
public import PathLaws.Frozen.KH.Queues.PinnedPath
public import PathLaws.Frozen.KH.Queues.IsD
public import PathLaws.Frozen.KH.Queues.IsR
public import PathLaws.Frozen.KH.Queues.PinnedPathCoeFun
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
import KPZHorizon.InputsLaw

@[expose] public section

open MeasureTheory ProbabilityTheory PathLaws.Queues PathLaws

universe u

namespace KPZHorizon

theorem burke_product_law
    {Ω : Type u} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (β : PositiveTemperature) (a b : ℝ) (hab : a < b)
    (B Y : Ω → PinnedPath)
    (hB : is_two_sided_brownian_with_drift (fun ω => (B ω).1) P 1 a)
    (hY : is_two_sided_brownian_with_drift (fun ω => (Y ω).1) P 1 b)
    (hInd : IndepFun B Y P) :
    ∃ R D : Ω → PinnedPath,
      (∀ᵐ ω ∂P, is_r β (B ω) (Y ω) (R ω) ∧ is_d β (B ω) (Y ω) (D ω)) ∧
      IdentDistrib (fun ω => (R ω, D ω)) (fun ω => (B ω, Y ω)) P P :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZHorizon.burke_product_law_provider P β a b hab B Y hB hY hInd
-- FROZEN_ANCHOR_PROOF_END

-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZHorizon

end

-- FROZEN_ANCHOR_SUFFIX_END
