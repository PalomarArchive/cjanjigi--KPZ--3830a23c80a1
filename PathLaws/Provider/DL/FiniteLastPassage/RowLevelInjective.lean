module

public import PathLaws.LastPassage.FiniteIndexGap

@[expose] public section

namespace PathLaws.DL

/-- The exact finite-row specialization of DOV §2.1. -/
theorem rowLevel_injective_provider (k : ℕ) (ℓ : ℤ) :
    Function.Injective (rowLevel (k := k) ℓ) :=
  rowLevel_injective_aux k ℓ

end PathLaws.DL

end
