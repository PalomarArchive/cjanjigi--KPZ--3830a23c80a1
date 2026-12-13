-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZInvariance.Frozen.BI.K18MainTheorem.DriftReanchor
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import KPZInvariance.Provider.MainTheorem.ContinuousDriftReanchor

@[expose] public section

open MeasureTheory

namespace KPZInvariance

theorem continuous_driftReanchor (lam T : ℝ) :
    Continuous (driftReanchor lam T) ∧ Measurable (driftReanchor lam T) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZInvariance.continuous_driftReanchor_provider lam T
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZInvariance
-- FROZEN_ANCHOR_SUFFIX_END
