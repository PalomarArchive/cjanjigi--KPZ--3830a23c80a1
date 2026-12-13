module

public import HermiteSobolev.Space.Inclusion
public import HermiteSobolev.Gaussian.WeightedCoordinates
public import HermiteSobolev.Frozen.Space.IsHilbertSchmidt

/-! The reciprocal-weight Hilbert–Schmidt calculation (`sec:WNsetting`). -/

@[expose] public noncomputable section

namespace HermiteSobolev

open MeasureTheory
open scoped SchwartzMap

/-- The normalized Sobolev basis has reciprocal-weight image norms (`sec:WNsetting`). -/
theorem Inclusion.norm_sobolevBasis (ι : Inclusion) (i : ℕ × ℕ) :
    ‖ι.val (sobolevBasis i)‖ = (hermiteWeight i)⁻¹ := by
  obtain ⟨b, hb, _⟩ := Hermite.exists_unique_plane_hilbertBasis
  have hw : 0 < hermiteWeight i := by unfold hermiteWeight; positivity
  -- Undo the normalization in the complete plane Hermite basis.
  rw [inclusion_sobolev_basis_eq_smul ι b hb i, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw.le),
    b.orthonormal.norm_eq_one, mul_one]

/-- The inclusion is Hilbert–Schmidt, with the double sum of reciprocal weights
prescribed in Appendix A (`sec:WNsetting`). -/
theorem Inclusion.isHilbertSchmidt_and_tsum_norm_sq (ι : Inclusion) :
    IsHilbertSchmidt sobolevBasis ι.val ∧
    Summable (fun i : ℕ × ℕ => (16 * (1 + (i.1 : ℝ) + (i.2 : ℝ)) ^ 4)⁻¹) ∧
    (∑' i : ℕ × ℕ, ‖ι.val (sobolevBasis i)‖ ^ 2) =
      ∑' m : ℕ, ∑' n : ℕ, (16 * (1 + (m : ℝ) + (n : ℝ)) ^ 4)⁻¹ :=
by
  -- Square the reciprocal-weight norm from the normalized basis calculation.
  have hsq (i : ℕ × ℕ) : ‖ι.val (sobolevBasis i)‖ ^ 2 =
      (16 * (1 + (i.1 : ℝ) + (i.2 : ℝ)) ^ 4)⁻¹ := by
    rw [Inclusion.norm_sobolevBasis, inv_pow]
    congr 1
    unfold hermiteWeight
    ring
  -- The reciprocal-weight series converges by the coordinate estimate.
  have hs := summable_reciprocal_hermite_weights
  refine ⟨?_, hs, ?_⟩
  · unfold IsHilbertSchmidt
    exact hs.congr (fun i => (hsq i).symm)
  · -- Rearrange the summable family as the prescribed iterated sum.
    simp_rw [hsq]
    exact hs.tsum_prod

/-- The Hilbert–Schmidt inclusion calculation of Appendix A (`sec:WNsetting`). -/
theorem inclusion_hilbert_schmidt_provider (ι : Inclusion) :
    IsHilbertSchmidt sobolevBasis ι.val ∧
    Summable (fun i : ℕ × ℕ => (16 * (1 + (i.1 : ℝ) + (i.2 : ℝ)) ^ 4)⁻¹) ∧
    (∑' i : ℕ × ℕ, ‖ι.val (sobolevBasis i)‖ ^ 2) =
      ∑' m : ℕ, ∑' n : ℕ, (16 * (1 + (m : ℝ) + (n : ℝ)) ^ 4)⁻¹ :=
  Inclusion.isHilbertSchmidt_and_tsum_norm_sq ι

end HermiteSobolev
