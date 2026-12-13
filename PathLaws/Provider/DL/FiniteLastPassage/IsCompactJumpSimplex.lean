module

public import PathLaws.LastPassage.FiniteSimplex

@[expose] public section

namespace PathLaws.DL

/-- The exact DOV §2.1 IsCompactJumpSimplex interface, obtained from the finite-simplex result. -/
theorem isCompact_jumpSimplex_provider (k : ℕ) (xy : TimeInterval) :
    IsCompact (jumpSimplex k xy) := by
  exact isCompact_jumpSimplex_ordinary k xy

end PathLaws.DL

end
