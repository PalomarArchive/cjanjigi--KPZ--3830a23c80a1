module

public import HermiteSobolev.Frozen.Symmetry.L2Actions
public import HermiteSobolev.Mixing.AffineDecayIntegral

/-!
# L² affine correlation decay

The iterated action formulas turn the L² inner products into the integral
correlations of `sec:WNsetting`, giving the decay used in `prop:mixing`.
-/

@[expose] public section

namespace HermiteSobolev

open MeasureTheory Filter
open scoped Topology

/-- Iterated shifts act by the accumulated translation (`sec:WNsetting`). -/
theorem l2Action_iterate_shift_ae (U : L2Actions) (s y : ℝ) (f : L2) (n : ℕ) :
    ((⇑(U.val (.shift s y)))^[n] f : Plane → ℝ) =ᵐ[volume]
      fun z => (f : Plane → ℝ) (z.1 + n * s, z.2 + n * y) := by
  induction n with
  | zero => simp only [Function.iterate_zero_apply, Nat.cast_zero, zero_mul, add_zero]; rfl
  | succ n ih =>
    -- Pull the induction identity back through the volume-preserving shift.
    have hp := (measurePreserving_plane_shift s y).quasiMeasurePreserving.ae ih
    have hu := U.property (.shift s y) ((⇑(U.val (.shift s y)))^[n] f)
    rw [Function.iterate_succ_apply']
    filter_upwards [hu, hp] with z hz hi
    rw [hz]
    change ((⇑(U.val (.shift s y)))^[n] f) (z.1 + s, z.2 + y) = _
    rw [hi]
    congr 1
    simp only [Nat.cast_succ]
    congr 1 <;> ring

/-- Iterated shears accumulate their vertical displacement (`sec:WNsetting`). -/
theorem l2Action_iterate_shear_ae (U : L2Actions) (s a : ℝ) (f : L2) (n : ℕ) :
    ((⇑(U.val (.shear s a)))^[n] f : Plane → ℝ) =ᵐ[volume]
      fun z => (f : Plane → ℝ) (z.1, z.2 + n * a * (z.1 - s)) := by
  induction n with
  | zero => simp only [Function.iterate_zero_apply, Nat.cast_zero, zero_mul, add_zero]; rfl
  | succ n ih =>
    -- The first coordinate stays fixed when pulling back the induction identity.
    have hp := (measurePreserving_plane_shear s a).quasiMeasurePreserving.ae ih
    have hu := U.property (.shear s a) ((⇑(U.val (.shear s a)))^[n] f)
    rw [Function.iterate_succ_apply']
    filter_upwards [hu, hp] with z hz hi
    rw [hz]
    change ((⇑(U.val (.shear s a)))^[n] f) (z.1, z.2 + a * (z.1 - s)) = _
    rw [hi]
    congr 1
    simp only [Nat.cast_succ]
    congr 1
    ring

/-- Nontrivial shift correlations vanish on L² (`sec:WNsetting`, `prop:mixing`). -/
theorem L2Actions.tendsto_inner_iterate_shift_zero
    (U : L2Actions) (f g : L2) (s y : ℝ) (hsy : (s, y) ≠ (0, 0)) :
    Tendsto (fun n : ℕ => inner ℝ ((⇑(U.val (.shift s y)))^[n] f) g) atTop (𝓝 0) := by
  -- Identify each inner product with the absolutely integrable correlation.
  have heq (n : ℕ) : inner ℝ ((⇑(U.val (.shift s y)))^[n] f) g =
      ∫ z : Plane, f (z.1 + n * s, z.2 + n * y) * g z := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [l2Action_iterate_shift_ae U s y f n] with z hz
    change g z * _ = _
    rw [hz, mul_comm]
    rfl
  simp_rw [heq]
  exact (tendsto_shift_correlation_zero f g (Lp.memLp f) (Lp.memLp g) s y hsy).2

/-- Nonzero shear correlations vanish on L² (`sec:WNsetting`, `prop:mixing`). -/
theorem L2Actions.tendsto_inner_iterate_shear_zero
    (U : L2Actions) (f g : L2) (s a : ℝ) (ha : a ≠ 0) :
    Tendsto (fun n : ℕ => inner ℝ ((⇑(U.val (.shear s a)))^[n] f) g) atTop (𝓝 0) := by
  -- Identify each inner product with the absolutely integrable correlation.
  have heq (n : ℕ) : inner ℝ ((⇑(U.val (.shear s a)))^[n] f) g =
      ∫ z : Plane, f (z.1, z.2 + n * a * (z.1 - s)) * g z := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [l2Action_iterate_shear_ae U s a f n] with z hz
    change g z * _ = _
    rw [hz, mul_comm]
    rfl
  simp_rw [heq]
  exact (tendsto_shear_correlation_zero f g (Lp.memLp f) (Lp.memLp g) s a ha).2

end HermiteSobolev
