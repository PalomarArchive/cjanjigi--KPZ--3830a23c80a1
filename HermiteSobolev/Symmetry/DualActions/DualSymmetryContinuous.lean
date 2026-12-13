module

public import HermiteSobolev.Symmetry.DualActions

/-!
Continuity and linearity of inverse pullback on the Hermite–Sobolev dual
(`sec:WNsetting`, `S9`).
-/

@[expose] public noncomputable section

namespace HermiteSobolev

/-- The approved dual-action result in `sec:WNsetting` (`S7`, `S9`). -/
theorem dual_symmetry_continuous_provider (ι : Inclusion) (U : L2Actions) (R : TestActions ι U)
    (q : Symmetry) : Continuous (dualSymmetry R q) ∧
      IsLinearMap ℝ (dualSymmetry R q) :=
  TestActions.continuous_linear_dualSymmetry ι U R q

end HermiteSobolev
