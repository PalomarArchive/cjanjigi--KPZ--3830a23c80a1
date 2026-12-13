module

public import HermiteSobolev.Frozen.Symmetry.DualSymmetry
public import HermiteSobolev.Space.Inclusion
public import HermiteSobolev.Symmetry.L2Actions

/-! Inverse test actions and dual automorphisms for `S7`, `S9`, and `sec:WNsetting`. -/

@[expose] public noncomputable section

namespace HermiteSobolev
open MeasureTheory

/-- The inverse parameter gives the inverse test operator (`S7`). -/
theorem TestActions.map_inverseSymmetry (ι : Inclusion) (U : L2Actions) (R : TestActions ι U)
    (q : Symmetry) : R.val (inverseSymmetry q) = (R.val q).symm := by
  -- Inclusion injectivity reduces the test identity to the shared L² inverse law.
  have hi (g : H) : R.val (inverseSymmetry q) (R.val q g) = g := by
    apply (Inclusion.continuous_injective_denseRange ι).2.1
    rw [R.property, R.property, U.apply_inverse]
  apply ContinuousLinearEquiv.ext
  funext f
  simpa only [ContinuousLinearEquiv.apply_symm_apply] using hi ((R.val q).symm f)

/-- Inverse pullback is continuous and linear on the dual (`sec:WNsetting`). -/
theorem TestActions.continuous_linear_dualSymmetry (ι : Inclusion) (U : L2Actions) (R : TestActions ι U)
    (q : Symmetry) : Continuous (dualSymmetry R q) ∧
      IsLinearMap ℝ (dualSymmetry R q) := by
  exact ⟨(dualSymmetry R q).continuous, (dualSymmetry R q).isLinear⟩

/-- Inverse pullback defines the unique dual automorphism family (`S9`). -/
theorem TestActions.exists_unique_dualAutomorphisms (ι : Inclusion) (U : L2Actions)
    (R : TestActions ι U) :
    ∃! G : Symmetry → HDual ≃L[ℝ] HDual,
      ∀ q, (G q).toContinuousLinearMap = dualSymmetry R q := by
  -- The standard arrow equivalence precomposes with the inverse test action.
  let G : Symmetry → HDual ≃L[ℝ] HDual := fun q =>
    (R.val q).arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ)
  have hG (q : Symmetry) : (G q).toContinuousLinearMap = dualSymmetry R q := by
    ext φ f
    change φ ((R.val q).symm f) = φ (R.val (inverseSymmetry q) f)
    rw [TestActions.map_inverseSymmetry ι U R q]
  refine ⟨G, hG, ?_⟩
  -- Equality of the underlying continuous linear maps determines each equivalence.
  intro G' hG'
  funext q
  apply ContinuousLinearEquiv.ext
  exact congrArg (fun T : HDual →L[ℝ] HDual => (T : HDual → HDual))
    ((hG' q).trans (hG q).symm)

/-- The approved dual-action result in `sec:WNsetting` (`S7`, `S9`). -/
theorem test_action_inverse_provider (ι : Inclusion) (U : L2Actions) (R : TestActions ι U)
    (q : Symmetry) : R.val (inverseSymmetry q) = (R.val q).symm :=
  TestActions.map_inverseSymmetry ι U R q

end HermiteSobolev
