module

public import PathLaws.LastPassage.FiniteSimplex

@[expose] public section

namespace PathLaws.DL

/-- The exact DOV §2.1 JumpSimplexNonempty interface, obtained from the finite-simplex result. -/
theorem jumpSimplex_nonempty_provider (k : ℕ) (xy : TimeInterval) :
    (jumpSimplex k xy).Nonempty := by
  exact jumpSimplex_nonempty_ordinary k xy

end PathLaws.DL

end
