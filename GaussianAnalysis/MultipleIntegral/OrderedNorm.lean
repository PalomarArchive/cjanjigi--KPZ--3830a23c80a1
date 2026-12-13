module

public import GaussianAnalysis.WhiteNoise.Defs
public import GaussianAnalysis.MultipleIntegral.Defs
public import GaussianAnalysis.Frozen.KH.MultipleIntegralOrderedNorm.IsAtomlessMeasure
public import GaussianAnalysis.Frozen.KH.MultipleIntegralOrderedNorm.IsOrderedKernel
public import GaussianAnalysis.Frozen.KH.MultipleIntegralOrderedNorm.SymmetrizeKernel
public import GaussianAnalysis.MultipleIntegral.TimeCellProducts
public import GaussianAnalysis.Transform.Permutation
public import Mathlib.Data.Fintype.Perm

@[expose] public section

open MeasureTheory

namespace GaussianAnalysis.MultipleIntegral

private theorem integral_sq_eq_norm_sq {α : Type*} [MeasurableSpace α]
    {ν : Measure α} (f : Lp ℝ 2 ν) : ∫ x, f x ^ 2 ∂ν = ‖f‖ ^ 2 := by
  simpa only [L2.inner_def, RCLike.inner_apply, conj_trivial, ← sq] using
    (real_inner_self_eq_norm_sq f)

/-- Different Wiener chaos orders have zero cross moment; H, orthogonality preceding eq:Ikfbd. -/
theorem integral_mul_eq_zero_of_ne_core {T Ω : Type*}
    [MeasurableSpace T] [MeasurableSpace Ω] (μ : Measure T) [SigmaFinite μ]
    (hμ : IsAtomlessMeasure μ)
    (P : Measure Ω) (W : Lp ℝ 2 μ → Ω → ℝ) (hW : IsWhiteNoise μ P W)
    (k j : ℕ) (hkj : k ≠ j)
    (I : Lp ℝ 2 (Measure.pi (fun _ : Fin k => μ)) →L[ℝ] Lp ℝ 2 P)
    (J : Lp ℝ 2 (Measure.pi (fun _ : Fin j => μ)) →L[ℝ] Lp ℝ 2 P)
    (hI : IsOffDiagonalMultipleWienerIntegral μ P W k I)
    (hJ : IsOffDiagonalMultipleWienerIntegral μ P W j J)
    (f : Lp ℝ 2 (Measure.pi (fun _ : Fin k => μ)))
    (g : Lp ℝ 2 (Measure.pi (fun _ : Fin j => μ))) :
    Integrable (fun ω => (I f : Ω → ℝ) ω * (J g : Ω → ℝ) ω) P ∧
      ∫ ω, (I f : Ω → ℝ) ω * (J g : Ω → ℝ) ω ∂P = 0 :=
by
  refine ⟨(Lp.memLp (I f)).integrable_mul (Lp.memLp (J g)), ?_⟩
  have horth := inner_offDiagonal_eq_zero_of_ne μ hμ P W hW k j hkj I J hI hJ f g
  simpa only [L2.inner_def, RCLike.inner_apply, conj_trivial, mul_comm] using horth

/-- The variance is the factorial times the squared norm of the symmetrized kernel; H eq:Ikfbd, KH-E28. -/
theorem integral_sq_eq_factorial_mul_norm_symmetrizeKernel_sq_core {T Ω : Type*}
    [MeasurableSpace T] [MeasurableSpace Ω] (μ : Measure T) [SigmaFinite μ]
    (hμ : IsAtomlessMeasure μ)
    (P : Measure Ω) (W : Lp ℝ 2 μ → Ω → ℝ) (hW : IsWhiteNoise μ P W)
    (k : ℕ) (I : Lp ℝ 2 (Measure.pi (fun _ : Fin k => μ)) →L[ℝ] Lp ℝ 2 P)
    (hI : IsOffDiagonalMultipleWienerIntegral μ P W k I)
    (f : Lp ℝ 2 (Measure.pi (fun _ : Fin k => μ))) :
    Integrable (fun ω => (I f : Ω → ℝ) ω ^ 2) P ∧
      ∫ ω, (I f : Ω → ℝ) ω ^ 2 ∂P =
        (Nat.factorial k : ℝ) * ‖symmetrizeKernel μ k f‖ ^ 2 :=
by
  classical
  refine ⟨(memLp_two_iff_integrable_sq (Lp.aestronglyMeasurable (I f))).1 (Lp.memLp _), ?_⟩
  let U (σ : Equiv.Perm (Fin k)) : Lp ℝ 2 (Measure.pi (fun _ : Fin k => μ)) →ₗᵢ[ℝ] Lp ℝ 2 (Measure.pi (fun _ : Fin k => μ)) :=
    Lp.compMeasurePreservingₗᵢ ℝ _ (measurePreserving_piCongrLeft (fun _ : Fin k => μ) σ)
  -- Coordinate permutations leave the off-diagonal integral unchanged.
  have hperm (σ : Equiv.Perm (Fin k)) : I (U σ f) = I f := by
    obtain ⟨V, hV, hIV⟩ := exists_offDiagonalMultipleWienerIntegral_permutation μ hμ P W k I hI σ.symm
    have hUV : U σ f = V f := by
      apply Lp.ext
      filter_upwards [Lp.coeFn_compMeasurePreserving f (measurePreserving_piCongrLeft (fun _ : Fin k => μ) σ), hV f] with q hq hv
      change (Lp.compMeasurePreserving _ (measurePreserving_piCongrLeft (fun _ : Fin k => μ) σ) f) q = (V f) q
      rw [hq, hv]
      apply congrArg (fun z => f z)
      funext i
      change (MeasurableEquiv.piCongrLeft (fun _ : Fin k => T) σ q) i = q (σ.symm i)
      nth_rw 1 [← σ.apply_symm_apply i]
      exact MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => T) σ q (σ.symm i)
    rw [hUV]
    exact congrArg (fun L => L f) hIV
  -- Averaging the permutations therefore preserves the integral.
  have hsym : I (symmetrizeKernel μ k f) = I f := by
    simp only [symmetrizeKernel, map_smul, map_sum]
    change (Nat.factorial k : ℝ)⁻¹ • (∑ σ : Equiv.Perm (Fin k), I (U σ f)) = I f
    simp only [hperm, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    rw [inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)), one_smul]
  -- Apply the permutation identity with the symmetrized first kernel.
  have hcross := inner_offDiagonal_eq_sum_permutations μ hμ P W hW k I hI
    (symmetrizeKernel μ k f) f
  have havg : (Nat.factorial k : ℝ) * inner ℝ (symmetrizeKernel μ k f)
      (symmetrizeKernel μ k f) =
      ∑ σ : Equiv.Perm (Fin k), inner ℝ (symmetrizeKernel μ k f) (U σ f) := by
    have hin : inner ℝ (symmetrizeKernel μ k f) (symmetrizeKernel μ k f) =
        (Nat.factorial k : ℝ)⁻¹ *
          ∑ σ : Equiv.Perm (Fin k), inner ℝ (symmetrizeKernel μ k f) (U σ f) := by
      nth_rw 2 [symmetrizeKernel]
      rw [inner_smul_right, inner_sum]
      rfl
    rw [hin, ← mul_assoc,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)), one_mul]
  rw [hsym] at hcross
  rw [integral_sq_eq_norm_sq, ← real_inner_self_eq_norm_sq, hcross]
  change (∑ σ : Equiv.Perm (Fin k), inner ℝ (symmetrizeKernel μ k f) (U σ f)) = _
  rw [← havg, real_inner_self_eq_norm_sq]

/-- The general variance bound has the factorial constant; H eq:Ikfbd and L2diffWN, KH-E28. -/
theorem integral_sq_le_factorial_mul_integral_sq_core {T Ω : Type*}
    [MeasurableSpace T] [MeasurableSpace Ω] (μ : Measure T) [SigmaFinite μ]
    (hμ : IsAtomlessMeasure μ)
    (P : Measure Ω) (W : Lp ℝ 2 μ → Ω → ℝ) (hW : IsWhiteNoise μ P W)
    (k : ℕ) (I : Lp ℝ 2 (Measure.pi (fun _ : Fin k => μ)) →L[ℝ] Lp ℝ 2 P)
    (hI : IsOffDiagonalMultipleWienerIntegral μ P W k I)
    (f : Lp ℝ 2 (Measure.pi (fun _ : Fin k => μ))) :
    Integrable (fun q => (f : (Fin k → T) → ℝ) q ^ 2)
        (Measure.pi (fun _ : Fin k => μ)) ∧
      Integrable (fun ω => (I f : Ω → ℝ) ω ^ 2) P ∧
      ∫ ω, (I f : Ω → ℝ) ω ^ 2 ∂P ≤
        (Nat.factorial k : ℝ) *
          ∫ q, (f : (Fin k → T) → ℝ) q ^ 2 ∂Measure.pi (fun _ : Fin k => μ) :=
by
  classical
  refine ⟨(memLp_two_iff_integrable_sq (Lp.aestronglyMeasurable f)).1 (Lp.memLp _),
    (memLp_two_iff_integrable_sq (Lp.aestronglyMeasurable (I f))).1 (Lp.memLp _), ?_⟩
  -- Bound each permutation term by Cauchy–Schwarz and its invariant norm.
  rw [integral_sq_eq_norm_sq, integral_sq_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    inner_offDiagonal_eq_sum_permutations μ hμ P W hW k I hI]
  calc
    _ ≤ ∑ _σ : Equiv.Perm (Fin k), ‖f‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro σ _
      have h := real_inner_le_norm f
        (Lp.compMeasurePreserving _ (measurePreserving_piCongrLeft (fun _ : Fin k => μ) σ) f)
      simpa only [Lp.norm_compMeasurePreserving, pow_two] using h
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm,
        Fintype.card_fin, nsmul_eq_mul]

/-- A kernel supported on one strict ordering has variance equal to its squared norm; H eq:Ikfbd, KH-E28. -/
theorem integral_sq_eq_integral_sq_of_is_ordered_kernel_core {T Ω : Type*}
    [MeasurableSpace T] [MeasurableSpace Ω] (μ : Measure T) [SigmaFinite μ]
    (hμ : IsAtomlessMeasure μ)
    (P : Measure Ω) (W : Lp ℝ 2 μ → Ω → ℝ) (hW : IsWhiteNoise μ P W)
    (k : ℕ) (I : Lp ℝ 2 (Measure.pi (fun _ : Fin k => μ)) →L[ℝ] Lp ℝ 2 P)
    (hI : IsOffDiagonalMultipleWienerIntegral μ P W k I)
    (τ : T → ℝ) (f : Lp ℝ 2 (Measure.pi (fun _ : Fin k => μ)))
    (hf : is_ordered_kernel μ τ k f) :
    Integrable (fun q => (f : (Fin k → T) → ℝ) q ^ 2)
        (Measure.pi (fun _ : Fin k => μ)) ∧
      Integrable (fun ω => (I f : Ω → ℝ) ω ^ 2) P ∧
      ∫ ω, (I f : Ω → ℝ) ω ^ 2 ∂P =
        ∫ q, (f : (Fin k → T) → ℝ) q ^ 2 ∂Measure.pi (fun _ : Fin k => μ) :=
by
  refine ⟨(memLp_two_iff_integrable_sq (Lp.aestronglyMeasurable f)).1 (Lp.memLp _),
    (memLp_two_iff_integrable_sq (Lp.aestronglyMeasurable (I f))).1 (Lp.memLp _), ?_⟩
  -- Only the identity permutation contributes on the ordered support.
  have hisom := inner_offDiagonal_of_strictMono μ hμ P W hW k I hI τ f f hf hf
  simpa only [L2.inner_def, RCLike.inner_apply, conj_trivial, ← sq] using hisom

end GaussianAnalysis.MultipleIntegral

end
