-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KH.BrownianTools.IsTwoSidedBrownianWithDrift
public import PathLaws.Frozen.KH.Queues.PositiveTemperature
public import PathLaws.Frozen.KH.Queues.PinnedPath
public import KPZHorizon.Frozen.FiniteLaw.OrderedDrifts
public import KPZHorizon.Frozen.FiniteLaw.IsNu
public import KPZHorizon.Frozen.Multiline.IsMultilineUpdate
public import PathLaws.Frozen.KH.Queues.PinnedPathCoeFun
public import Mathlib.Probability.HasLaw
import KPZHorizon.MultilineInvariant

@[expose] public section

open MeasureTheory ProbabilityTheory PathLaws.Queues PathLaws

universe u

namespace KPZHorizon

theorem multiline_invariant_distribution
    {Ω : Type u} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (β : PositiveTemperature) (n : ℕ) (hn : 0 < n)
    (a : ℝ) (lam : OrderedDrifts n)
    (hlampos : ∀ i, 0 < lam.1 i) (ha : a < lam.1 ⟨0, hn⟩)
    (ν : Measure (Fin n → PinnedPath)) (hν : is_nu lam ν)
    (B : Ω → PinnedPath) (Y : Ω → (Fin n → PinnedPath))
    (hB : is_two_sided_brownian_with_drift (fun ω => (B ω).1) P 1 a)
    (hY : HasLaw Y ν P) (hInd : IndepFun B Y P) :
    ∃ (C : Ω → (Fin (n + 1) → PinnedPath))
      (Ybar : Ω → (Fin n → PinnedPath)),
      (∀ᵐ ω ∂P, is_multiline_update β (B ω) (Y ω) (C ω) (Ybar ω)) ∧
        HasLaw Ybar ν P :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZHorizon.multiline_invariant_distribution_provider P β n hn a lam hlampos ha ν hν B Y hB hY hInd
-- FROZEN_ANCHOR_PROOF_END

-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZHorizon

end

-- FROZEN_ANCHOR_SUFFIX_END
