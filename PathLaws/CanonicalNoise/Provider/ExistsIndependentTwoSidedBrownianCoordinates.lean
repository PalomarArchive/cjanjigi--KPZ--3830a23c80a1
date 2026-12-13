module

public import PathLaws.Frozen.BI.P2TwoSided.IsTwoSidedBrownianReal
public import PathLaws.Brownian.IndependentCoordinates

/-!
Reserved provider for `PathLaws.exists_independent_two_sided_brownian_coordinates` in
`PathLaws/Frozen/CanonicalNoise/ExistsIndependentTwoSidedBrownianCoordinates.lean` (sec:notation, sec:prob-space, sec:WNsetting).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace PathLaws

/-- Independent standard two-sided Brownian coordinates exist (`sec:notation`, `sec:prob-space`, `sec:WNsetting`). -/
theorem exists_independent_two_sided_brownian_coordinates_provider :
    ∃ Q : Measure (ℕ → C(ℝ, ℝ)),
      IsProbabilityMeasure Q ∧
      iIndepFun (fun n (b : ℕ → C(ℝ, ℝ)) => b n) Q ∧
      ∀ n : ℕ,
        IsTwoSidedBrownianReal (fun b : ℕ → C(ℝ, ℝ) => b n) Q :=
  exists_independent_two_sided_brownian_coordinates_aux

end PathLaws

end
