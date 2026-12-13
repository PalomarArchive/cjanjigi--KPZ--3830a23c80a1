module

public import ExtremeDecomposition.Frozen.Markov.MarkovProcess.ProcessPath
public import ExtremeDecomposition.Provider.Limits.SupportSystem.IsBSpaceOfStandardBorelSpace

@[expose] public section

open MeasureTheory

namespace ExtremeDecomposition

/-- Dynkin §§7.1, 9.2: a countable product of standard Borel state spaces is a B-space. -/
theorem processPath_isBSpace_provider {S : Type*} [Countable S] (E : S → Type*)
    [∀ s, MeasurableSpace (E s)] [∀ s, StandardBorelSpace (E s)] :
    IsBSpace (ProcessPath E) := by
  -- The countable path product is standard Borel.
  have hstandard : StandardBorelSpace (ProcessPath E) := inferInstance
  -- Apply the standard Borel support-system construction.
  exact @isBSpace_of_standardBorelSpace_provider (ProcessPath E) _ hstandard

end ExtremeDecomposition

end
