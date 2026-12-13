module

public import PathLaws.Brownian.Existence.OneSided

/-! # Compatibility provider for the frozen GreensCDRP interface -/

@[expose] public section

namespace GreensCDRP

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

/-- There is exactly one continuous one-sided Brownian coordinate law, the
foundational input for the bridge representation in `lem:BBest`. -/
theorem existsUnique_brownian_coordinate_law_provider :
    ∃! W : ProbabilityMeasure C(ℝ≥0, ℝ),
      IsBrownianReal (fun u w => w u) (W : Measure C(ℝ≥0, ℝ)) := by
  exact PathLaws.existsUnique_isBrownianReal_eval

end GreensCDRP

end
