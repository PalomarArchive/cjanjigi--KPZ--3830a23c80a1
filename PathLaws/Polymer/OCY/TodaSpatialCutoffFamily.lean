module

public import PathLaws.Polymer.OCY.TodaWhittaker
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

@[expose] public section

/-! # Smooth spatial cutoffs for the two-curve Toda state -/

open Set Filter
open scoped ContDiff Topology

namespace PathLaws.Polymer.OCY

/-- The spatial cutoff construction for O'Connell's Proposition 8.1 on the
joint two-curve state. The derivative bounds are uniform in the radius. -/
theorem exists_toda_spatial_cutoff_family (n : ℕ) :
    ∃ (χ : ℝ → (TodaState (n + 1) × TodaState n) → ℝ) (C : ℝ),
      0 ≤ C ∧ ∀ R, 1 ≤ R →
        ContDiff ℝ ∞ (χ R) ∧ HasCompactSupport (χ R) ∧
        (∀ z, 0 ≤ χ R z ∧ χ R z ≤ 1) ∧
        (∀ z ∈ Metric.closedBall 0 R, χ R z = 1) ∧
        (∀ m, m ≤ 2 → ∀ z, ‖iteratedFDeriv ℝ m (χ R) z‖ ≤ C) ∧
        (∀ m, 1 ≤ m → ∀ z ∈ Metric.ball 0 R, iteratedFDeriv ℝ m (χ R) z = 0) := by
  let E := TodaState (n + 1) × TodaState n
  let b : ContDiffBump (0 : E) := ⟨2, 4, by norm_num, by norm_num⟩
  let B (R : ℝ) : ContDiffBump (0 : E) :=
    ⟨2 * max R 1, 4 * max R 1, by have h : 0 < max R 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _); positivity,
      by have h : 0 < max R 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _); linarith⟩
  -- Compact support bounds every derivative of the fixed bump.
  obtain ⟨C, hC, hb⟩ := b.hasCompactSupport.exists_bound_iteratedFDeriv b.contDiff 2
  refine ⟨fun R => B R, C, hC, ?_⟩
  intro R hR
  have hmax : max R 1 = R := max_eq_left hR
  have hpos : 0 < R := lt_of_lt_of_le zero_lt_one hR
  refine ⟨(B R).contDiff, (B R).hasCompactSupport, ?_, ?_, ?_, ?_⟩
  · intro z
    exact ⟨(B R).nonneg, (B R).le_one⟩
  · intro z hz
    apply (B R).one_of_mem_closedBall
    rw [Metric.mem_closedBall, dist_zero_right] at hz ⊢
    change ‖z‖ ≤ 2 * max R 1
    rw [hmax]
    linarith
  · intro m hm z
    -- Positive rescaling has operator norm at most one for R ≥ 1.
    let A : E →L[ℝ] E := R⁻¹ • ContinuousLinearMap.id ℝ _
    have hA : ‖A‖ ≤ 1 := by
      apply A.opNorm_le_bound zero_le_one
      intro x
      simp only [A, smul_apply, ContinuousLinearMap.id_apply, norm_smul,
        Real.norm_eq_abs, abs_inv, abs_of_pos hpos, one_mul]
      exact mul_le_of_le_one_left (norm_nonneg x) ((inv_le_one₀ hpos).2 hR)
    have heq : (B R : E → ℝ) = (b : E → ℝ) ∘ A := by
      funext x
      simp only [ContDiffBump.apply, B, b, hmax, Function.comp_apply, A,
        smul_apply, ContinuousLinearMap.id_apply, sub_zero]
      congr 1
      all_goals simp only [mul_inv_rev, smul_smul, mul_comm]
      field_simp
    change ‖iteratedFDeriv ℝ m (B R : E → ℝ) z‖ ≤ C
    rw [heq, A.iteratedFDeriv_comp_right b.contDiff z (by exact_mod_cast le_top)]
    apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
    apply (mul_le_mul_of_nonneg_left
      (show (∏ _ : Fin m, ‖A‖) ≤ 1 from Finset.prod_le_one₀ (fun _ _ => norm_nonneg A)
        (fun _ _ => hA)) (norm_nonneg _)).trans
    rw [mul_one]
    exact hb m hm (A z)
  · intro m hm z hz
    -- The plateau is locally constant, hence all positive derivatives vanish.
    have hlocal : (B R : E → ℝ) =ᶠ[𝓝 z] 1 := by
      apply (B R).eventuallyEq_one_of_mem_ball
      rw [Metric.mem_ball, dist_zero_right] at hz ⊢
      change ‖z‖ < 2 * max R 1
      rw [hmax]
      linarith
    have heq := (hlocal.iteratedFDeriv (𝕜 := ℝ) m).self_of_nhds
    have hc : iteratedFDeriv ℝ m (fun _ : E => (1 : ℝ)) = 0 :=
      iteratedFDeriv_const_of_ne (by omega) 1
    change iteratedFDeriv ℝ m (B R : E → ℝ) z =
      iteratedFDeriv ℝ m (fun _ : E => (1 : ℝ)) z at heq
    rw [hc, Pi.zero_apply] at heq
    exact heq

end PathLaws.Polymer.OCY
