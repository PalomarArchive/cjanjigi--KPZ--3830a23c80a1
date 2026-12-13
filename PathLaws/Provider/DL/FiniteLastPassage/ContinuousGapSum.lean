module

public import PathLaws.LastPassage.FiniteSimplex

@[expose] public section

namespace PathLaws.DL

/-- The exact DOV §2.1 ContinuousGapSum interface, obtained from the finite-simplex result. -/
theorem continuous_gapSum_provider {k : ℕ} (f : RowProfiles k) (xy : TimeInterval) :
    Continuous (gapSum f (xy := xy)) := by
  exact continuous_gapSum_ordinary f xy

end PathLaws.DL

end
