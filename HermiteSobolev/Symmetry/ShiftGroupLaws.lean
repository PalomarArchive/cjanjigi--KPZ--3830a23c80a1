module

public import HermiteSobolev.Frozen.Symmetry.DualSymmetry
public import HermiteSobolev.Space.Inclusion
public import HermiteSobolev.Measure.AffineTransport

/-!
# Strict translation laws

The representative formulas in `S7` give the translation group laws on L².
Injectivity of the inclusion transfers them to tests, and inverse pullback
transfers them to the dual action in `sec:WNsetting`.
-/

@[expose] public section

namespace HermiteSobolev

open MeasureTheory

private theorem l2_shift_zero (U : L2Actions) (f : L2) :
    U.val (.shift 0 0) f = f := by
  -- The zero coordinate translation fixes every representative.
  apply Lp.ext
  filter_upwards [U.property (.shift 0 0) f] with p hp
  rcases p with ⟨a, b⟩
  simpa only [planeAction, add_zero] using hp

private theorem l2_shift_add (U : L2Actions) (s y t z : ℝ) (f : L2) :
    U.val (.shift (s + t) (y + z)) f =
      U.val (.shift s y) (U.val (.shift t z) f) := by
  -- Transport the inner representative formula through the outer translation.
  have hcomp := (measurePreserving_plane_shift s y).quasiMeasurePreserving.ae_eq_comp
    (U.property (.shift t z) f)
  apply Lp.ext
  filter_upwards [U.property (.shift (s + t) (y + z)) f,
    U.property (.shift s y) (U.val (.shift t z) f), hcomp] with p hsum houter hinner
  rcases p with ⟨a, b⟩
  exact hsum.trans (by
    simpa only [Function.comp_apply, planeAction, add_assoc] using hinner.symm.trans houter.symm)

private theorem test_shift_zero (ι : Inclusion) (U : L2Actions)
    (R : TestActions ι U) (f : H) : R.val (.shift 0 0) f = f := by
  -- The inclusion is injective and intertwines the test and L² actions.
  apply (Inclusion.continuous_injective_denseRange ι).2.1
  rw [R.property, l2_shift_zero]

private theorem test_shift_add (ι : Inclusion) (U : L2Actions)
    (R : TestActions ι U) (s y t z : ℝ) (f : H) :
    R.val (.shift (s + t) (y + z)) f =
      R.val (.shift s y) (R.val (.shift t z) f) := by
  -- Apply the same injective inclusion to the L² composition identity.
  apply (Inclusion.continuous_injective_denseRange ι).2.1
  rw [R.property, R.property, R.property, l2_shift_add]

/-- The dual translations satisfy the strict zero and addition laws
of `S7` and `sec:WNsetting`. -/
theorem dual_shift_zero_add
    (ι : HermiteSobolev.Inclusion)
    (U : HermiteSobolev.L2Actions)
    (R : HermiteSobolev.TestActions ι U)
    (G : HermiteSobolev.Symmetry →
      HermiteSobolev.HDual ≃L[ℝ] HermiteSobolev.HDual)
    (hG : ∀ q, (G q).toContinuousLinearMap =
      HermiteSobolev.dualSymmetry R q) :
    (∀ φ, G (.shift 0 0) φ = φ) ∧
    ∀ (s y t z : ℝ) (φ : HermiteSobolev.HDual),
      G (.shift (s + t) (y + z)) φ =
        G (.shift s y) (G (.shift t z) φ) := by
  -- Identify each prescribed automorphism with inverse pullback on tests.
  have heval (q : Symmetry) (φ : HDual) (f : H) :
      G q φ f = φ (R.val (inverseSymmetry q) f) := by
    change ((G q).toContinuousLinearMap φ) f = _
    rw [hG]
    rfl
  constructor
  · intro φ
    apply ContinuousLinearMap.ext
    intro f
    rw [heval]
    change φ (R.val (.shift (-0) (-0)) f) = φ f
    rw [neg_zero, test_shift_zero]
  · intro s y t z φ
    apply ContinuousLinearMap.ext
    intro f
    rw [heval, heval, heval]
    -- Inverse pullback reverses order; translations commute on the tests.
    change φ (R.val (.shift (-(s + t)) (-(y + z))) f) =
      φ (R.val (.shift (-t) (-z)) (R.val (.shift (-s) (-y)) f))
    have htime : -(s + t) = -t + -s := by ring
    have hspace : -(y + z) = -z + -y := by ring
    rw [htime, hspace, test_shift_add]

end HermiteSobolev
