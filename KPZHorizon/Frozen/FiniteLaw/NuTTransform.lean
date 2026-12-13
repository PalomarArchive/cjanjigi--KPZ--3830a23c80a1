-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KH.Queues.PositiveTemperature
public import PathLaws.Frozen.KH.Queues.PinnedPath
public import PathLaws.Frozen.KH.QueueScaling.TTransformPaths
public import KPZHorizon.Frozen.FiniteLaw.OrderedDrifts
public import KPZHorizon.Frozen.FiniteLaw.IsNu
public import KPZHorizon.Frozen.FiniteLaw.TTransformDrifts
public import PathLaws.Frozen.KH.Queues.PinnedPathCoeFun
public import KPZHorizon.FiniteLaw

@[expose] public section

open MeasureTheory PathLaws.Queues

namespace KPZHorizon

theorem nu_tTransform (γ : PositiveTemperature) (α : ℝ) {n : ℕ} (lam : OrderedDrifts n)
    (ν ν' : Measure (Fin n → PinnedPath)) (hν : is_nu lam ν)
    (hν' : is_nu (tTransformDrifts γ α lam) ν') :
    Measure.map (tTransformPaths γ α) ν = ν' :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZHorizon.nu_tTransform_provider γ α lam ν ν' hν hν'
-- FROZEN_ANCHOR_PROOF_END

-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZHorizon

end

-- FROZEN_ANCHOR_SUFFIX_END
