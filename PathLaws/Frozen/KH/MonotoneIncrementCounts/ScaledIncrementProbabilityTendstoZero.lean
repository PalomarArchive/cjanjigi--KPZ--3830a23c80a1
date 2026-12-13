-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KH.MonotoneIncrementCounts.HasStationaryIncrements
public import PathLaws.Frozen.KH.MonotoneIncrementCounts.IncrementExceedanceEvent
public import Mathlib.Data.PNat.Basic
public import Mathlib.MeasureTheory.Measure.Real
import PathLaws.KH.Provider.MonotoneIncrementCounts.ScaledIncrementProbabilityTendstoZero

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology

universe u

namespace PathLaws.Monotone

theorem scaled_increment_probability_tendsto_zero
    {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ → Ω → ℝ) (hX : ∀ t : ℝ, Measurable (X t))
    (hstat : has_stationary_increments X P)
    (hmono : ∀ᵐ ω ∂P, Monotone (fun t : ℝ => X t ω))
    (hcont : ∀ᵐ ω ∂P, Continuous (fun t : ℝ => X t ω))
    (hint : Integrable (fun ω => X 1 ω - X 0 ω) P)
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n : ℕ+ => ((n : ℕ) : ℝ) *
      P.real (incrementExceedanceEvent X 0 (((n : ℕ) : ℝ)⁻¹) ε))
      atTop (𝓝 0) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.Monotone.scaled_increment_probability_tendsto_zero_provider P X hX hstat hmono hcont hint ε hε
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.Monotone

end
-- FROZEN_ANCHOR_SUFFIX_END
