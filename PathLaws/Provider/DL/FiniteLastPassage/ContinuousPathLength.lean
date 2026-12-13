module

public import PathLaws.LastPassage.FiniteSimplex

@[expose] public section

namespace PathLaws.DL

/-- The exact DOV §2.1 ContinuousPathLength interface, obtained from the finite-simplex result. -/
theorem continuous_pathLength_provider {k : ℕ} (f : RowProfiles k) (xy : TimeInterval) :
    Continuous (pathLength f xy) := by
  exact continuous_pathLength_ordinary f xy

end PathLaws.DL

end
