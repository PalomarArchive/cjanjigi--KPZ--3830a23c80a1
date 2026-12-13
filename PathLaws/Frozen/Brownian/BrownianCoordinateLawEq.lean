-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.BrownianMotion.Basic
import PathLaws.Brownian.Provider.Uniqueness

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace PathLaws

theorem brownian_coordinate_law_eq :
    ∀ W W' : ProbabilityMeasure C(ℝ≥0, ℝ),
      IsBrownianReal (fun u w => w u) (W : Measure C(ℝ≥0, ℝ)) →
      IsBrownianReal (fun u w => w u) (W' : Measure C(ℝ≥0, ℝ)) →
      W = W' :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact PathLaws.Provider.brownian_coordinate_law_eq
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws

end
-- FROZEN_ANCHOR_SUFFIX_END
