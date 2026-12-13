-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KH.Queues.PositiveTemperature
public import PathLaws.Frozen.KH.Queues.PinnedPath
public import KPZHorizon.Frozen.StateSpace.YSpaceReal
public import KPZHorizon.Frozen.StateSpace.XSpaceReal
public import KPZHorizon.Frozen.StateSpace.IsScriptD
public import KPZHorizon.Frozen.FiniteLaw.OrderedDrifts
public import KPZHorizon.Frozen.FiniteLaw.IsNu
public import KPZHorizon.Frozen.FiniteLaw.IsMu
public import PathLaws.Frozen.KH.Queues.PinnedPathCoeFun
public import KPZHorizon.FiniteLaw

@[expose] public section

open MeasureTheory PathLaws.Queues

namespace KPZHorizon

theorem mu_pushforward_on_ySpace (β : PositiveTemperature) {n : ℕ}
    (lam : OrderedDrifts n) (ν : Measure (Fin n → PinnedPath)) (hν : is_nu lam ν) :
    ∃ νY : Measure (ySpaceReal n), IsProbabilityMeasure νY ∧
      Measure.map Subtype.val νY = ν ∧
      ∃ F : ySpaceReal n → xSpaceReal n,
        (∀ Y, is_script_d β Y.1 (F Y).1) ∧ Measurable F ∧
          ∀ μ : Measure (Fin n → PinnedPath),
            is_mu β lam μ ↔ μ = Measure.map (fun Y => (F Y).1) νY :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZHorizon.mu_pushforward_on_ySpace_provider β lam ν hν
-- FROZEN_ANCHOR_PROOF_END

-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZHorizon

end

-- FROZEN_ANCHOR_SUFFIX_END
