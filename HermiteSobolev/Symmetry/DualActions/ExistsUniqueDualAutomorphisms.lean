module

public import HermiteSobolev.Symmetry.DualActions

/-!
The unique family of dual automorphisms induced by inverse pullback on tests
(`sec:WNsetting`, `S9`).
-/

@[expose] public noncomputable section

namespace HermiteSobolev

/-- The approved dual-action result in `sec:WNsetting` (`S7`, `S9`). -/
theorem exists_unique_dual_automorphisms_provider (ι : Inclusion) (U : L2Actions)
    (R : TestActions ι U) :
    ∃! G : Symmetry → HDual ≃L[ℝ] HDual,
      ∀ q, (G q).toContinuousLinearMap = dualSymmetry R q :=
  TestActions.exists_unique_dualAutomorphisms ι U R

end HermiteSobolev
