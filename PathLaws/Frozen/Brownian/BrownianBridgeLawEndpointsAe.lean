-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.BrownianMotion.Basic
public import PathLaws.Frozen.Assumptions.BrownianBridgeLaw
import PathLaws.Brownian.Provider.BridgeEndpoints

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace PathLaws

theorem brownianBridgeLaw_endpoints_ae :
    ∀ (W : ProbabilityMeasure C(ℝ≥0, ℝ)),
      IsBrownianReal (fun u w => w u) (W : Measure C(ℝ≥0, ℝ)) →
      ∀ {s t : ℝ} (h : s < t) (y x : ℝ),
        ∀ᵐ w ∂(brownianBridgeLaw h y x W : Measure C(↥(Set.Icc s t), ℝ)),
          w ⟨s, le_rfl, h.le⟩ = y ∧ w ⟨t, h.le, le_rfl⟩ = x :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact PathLaws.Provider.brownianBridgeLaw_endpoints_ae
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws

end
-- FROZEN_ANCHOR_SUFFIX_END
