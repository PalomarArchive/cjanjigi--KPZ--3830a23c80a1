module

public import HermiteSobolev.Hermite.Oscillator
public import HermiteSobolev.Hermite.PlaneBasis
public import HermiteSobolev.Hermite.Coefficients

/-! # Iterated oscillator coefficients

Coefficient induction and Parseval give all orders of weighted summability in
Appendix A, `sec:WNsetting` and `eq:HermiteEV`.
-/

@[expose] public noncomputable section

namespace HermiteSobolev

open MeasureTheory
open scoped SchwartzMap

/-- Iteration of the oscillator coefficient identity and Parseval
(`sec:WNsetting`, `eq:HermiteEV`). -/
theorem oscillator_iterate_parseval
    (b : HilbertBasis (ℕ × ℕ) ℝ L2)
    (hb : ∀ i, (b i : Plane → ℝ) =ᵐ[volume] planeHermite i)
    (f : Schwartz) (j : ℕ) :
    (∀ i : ℕ × ℕ,
      Integrable (fun z => ((oscillator^[j]) f) z * planeHermite i z) volume ∧
      Integrable (fun z => f z * planeHermite i z) volume ∧
      (∫ z, ((oscillator^[j]) f) z * planeHermite i z) =
        (2 * (1 + (i.1 : ℝ) + (i.2 : ℝ))) ^ j * ∫ z, f z * planeHermite i z) ∧
    Summable (fun i : ℕ × ℕ =>
      (2 * (1 + (i.1 : ℝ) + (i.2 : ℝ))) ^ (2 * j) * (∫ z, f z * planeHermite i z) ^ 2) ∧
    ‖((oscillator^[j]) f).toLp 2 volume‖ ^ 2 =
      ∑' i : ℕ × ℕ, (2 * (1 + (i.1 : ℝ) + (i.2 : ℝ))) ^ (2 * j) *
        (∫ z, f z * planeHermite i z) ^ 2 := by
  -- Transfer one oscillator at a time to the Hermite coefficient.
  have hc : ∀ j i, Integrable (fun z => ((oscillator^[j]) f) z * planeHermite i z) volume ∧
      (∫ z, ((oscillator^[j]) f) z * planeHermite i z) =
        (2 * (1 + (i.1 : ℝ) + (i.2 : ℝ))) ^ j * ∫ z, f z * planeHermite i z := by
    intro k
    induction k with
    | zero =>
      intro i
      exact ⟨(Hermite.oscillator_coefficient f i.1 i.2).2.1, by simp⟩
    | succ k ih =>
      intro i
      have hs := Hermite.oscillator_coefficient ((oscillator^[k]) f) i.1 i.2
      rw [Function.iterate_succ_apply']
      refine ⟨hs.1, ?_⟩
      rw [hs.2.2, (ih i).2, pow_succ]
      ring
  -- Express the Hilbert basis coordinates by the iterated coefficients.
  let g := ((oscillator^[j]) f).toLp 2 volume
  have hcoord (i : ℕ × ℕ) :
      inner ℝ g (b i) * inner ℝ (b i) g =
        (2 * (1 + (i.1 : ℝ) + (i.2 : ℝ))) ^ (2 * j) *
          (∫ z, f z * planeHermite i z) ^ 2 := by
    rw [real_inner_comm (b i) g]
    change inner ℝ (b i) (((oscillator^[j]) f).toLp 2 volume) * inner ℝ (b i) (((oscillator^[j]) f).toLp 2 volume) = _
    rw [← b.repr_apply_apply, (schwartz_hermite_repr_eq_integral b hb _ i).2, (hc j i).2]
    rw [Nat.mul_comm 2 j, pow_mul]
    ring
  refine ⟨fun i => ⟨(hc j i).1, (hc 0 i).1, (hc j i).2⟩, ?_, ?_⟩
  · exact (b.summable_inner_mul_inner g g).congr hcoord
  · calc
      ‖g‖ ^ 2 = inner ℝ g g := (real_inner_self_eq_norm_sq g).symm
      _ = _ := (b.tsum_inner_mul_inner g g).symm.trans (tsum_congr hcoord)

/-- Schwartz Hermite coefficients are square summable at every polynomial
weight (`sec:WNsetting`). -/
theorem Hermite.summable_weighted_sq_coeff (f : Schwartz) (ℓ : ℕ) :
    (∀ i : ℕ × ℕ, Integrable (fun z => planeHermite i z * f z) volume) ∧
    Summable (fun i : ℕ × ℕ => (1 + (i.1 : ℝ) + (i.2 : ℝ)) ^ (2 * ℓ) *
      (∫ z, planeHermite i z * f z) ^ 2) := by
  obtain ⟨b, hb, _⟩ := Hermite.exists_unique_plane_hilbertBasis
  have h := oscillator_iterate_parseval b hb f ℓ
  refine ⟨fun i => ?_, ?_⟩
  · simpa only [mul_comm] using (h.1 i).2.1
  -- Remove the constant eigenvalue factor from the summable sequence.
  have hs := h.2.1.mul_left ((2 : ℝ) ^ (2 * ℓ))⁻¹
  apply hs.congr
  intro i
  simp only [mul_pow, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ (by norm_num : (2 : ℝ) ≠ 0)), one_mul]
  simp only [mul_comm]

/-- Weighted coefficient summability in `sec:WNsetting`. -/
theorem schwartz_hermite_summable_provider (f : Schwartz) (ℓ : ℕ) :
    (∀ i : ℕ × ℕ, Integrable (fun z => planeHermite i z * f z) volume) ∧
    Summable (fun i : ℕ × ℕ => (1 + (i.1 : ℝ) + (i.2 : ℝ)) ^ (2 * ℓ) *
      (∫ z, planeHermite i z * f z) ^ 2) :=
  Hermite.summable_weighted_sq_coeff f ℓ

end HermiteSobolev
