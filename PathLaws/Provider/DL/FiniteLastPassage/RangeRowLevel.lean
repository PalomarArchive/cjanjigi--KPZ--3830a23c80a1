module

public import PathLaws.LastPassage.FiniteIndexGap

@[expose] public section

namespace PathLaws.DL

/-- The exact finite-row specialization of DOV §2.1. -/
theorem range_rowLevel_provider (k : ℕ) (ℓ : ℤ) :
    Set.range (rowLevel (k := k) ℓ) = Set.Icc (ℓ - (k : ℤ)) ℓ :=
  range_rowLevel_aux k ℓ

end PathLaws.DL

end
