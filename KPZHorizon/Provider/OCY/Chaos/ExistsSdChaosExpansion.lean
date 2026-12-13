module

public import KPZHorizon.OCY.PicardInduction

@[expose] public section

open MeasureTheory ProbabilityTheory PathLaws GaussianAnalysis Filter
open PathLaws.Polymer.SemiDiscrete
open scoped NNReal

namespace KPZHorizon

/-- The semi-discrete polymer has the ordered Wiener chaos expansion and
second-moment series in H, OCYchaos and Ygamma2, with the boundary values of
KH-E39 and the Picard remainder of KH-E41. -/
theorem exists_sd_chaos_expansion_provider {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (B : ℤ → Ω → C(ℝ, ℝ)) (hBmeas : ∀ r, Measurable (B r))
    (hB : ∀ r, IsTwoSidedBrownianReal (B r) P) (hindep : iIndepFun B P) :
    ∃ W : Lp ℝ 2 sdNoiseMeasure → Ω → ℝ,
      IsWhiteNoise sdNoiseMeasure P W ∧
      GaussianAnalysis.MultipleIntegral.IsAtomlessMeasure sdNoiseMeasure ∧
      (∀ (r : ℤ) (a b : ℝ), a ≤ b →
        W (sdRowInterval r a b) =ᵐ[P] fun ω => B r ω b - B r ω a) ∧
    ∃ I : (k : ℕ) → SdMultipleIntegral P W k,
    ∃ hK : ∀ (k : ℕ) (mn : LevelInterval) (xy : OrderedEndpoints),
        MemLp (sdChaosKernel k mn xy) 2
          (Measure.pi (fun _ : Fin k => sdNoiseMeasure)),
      (∀ (mn : LevelInterval) (xy : OrderedEndpoints),
        sdChaosTerm P 0 (I 0) mn xy (hK 0 mn xy) =
          (PathLaws.Poisson.q (mn.1.2 - mn.1.1) (xy.1.2 - xy.1.1)) •
            Lp.const 2 P (1 : ℝ)) ∧
      (∀ (mn : LevelInterval) (x : ℝ) (k : ℕ), 1 ≤ k →
        sdChaosTerm P k (I k) mn ⟨(x, x), le_rfl⟩ (hK k mn _) = 0) ∧
      (∀ (k : ℕ) (mn : LevelInterval) (xy : OrderedEndpoints),
        Integrable (fun ω =>
          (sdChaosTerm P k (I k) mn xy (hK k mn xy) : Ω → ℝ) ω ^ 2) P ∧
        Integrable (fun z => sdChaosKernel k mn xy z ^ 2)
          (Measure.pi (fun _ : Fin k => sdNoiseMeasure)) ∧
        (∫ ω, (sdChaosTerm P k (I k) mn xy (hK k mn xy) : Ω → ℝ) ω ^ 2 ∂P) =
          ∫ z, sdChaosKernel k mn xy z ^ 2
            ∂Measure.pi (fun _ : Fin k => sdNoiseMeasure)) ∧
      (∀ (k : ℕ) (m : ℤ) (xy : OrderedEndpoints),
        Integrable (fun ω =>
          (sdChaosTerm P k (I k) ⟨(m, m), le_rfl⟩ xy
            (hK k ⟨(m, m), le_rfl⟩ xy) : Ω → ℝ) ω ^ 2) P ∧
        (∫ ω, (sdChaosTerm P k (I k) ⟨(m, m), le_rfl⟩ xy
          (hK k ⟨(m, m), le_rfl⟩ xy) : Ω → ℝ) ω ^ 2 ∂P) =
          PathLaws.Poisson.q 0 (xy.1.2 - xy.1.1) ^ 2 *
            (xy.1.2 - xy.1.1) ^ k / (k.factorial : ℝ)) ∧
      (∀ (k j : ℕ), k ≠ j → ∀ (mn : LevelInterval) (xy : OrderedEndpoints),
        Integrable (fun ω =>
          (sdChaosTerm P k (I k) mn xy (hK k mn xy) : Ω → ℝ) ω *
            (sdChaosTerm P j (I j) mn xy (hK j mn xy) : Ω → ℝ) ω) P ∧
        (∫ ω, (sdChaosTerm P k (I k) mn xy (hK k mn xy) : Ω → ℝ) ω *
          (sdChaosTerm P j (I j) mn xy (hK j mn xy) : Ω → ℝ) ω ∂P) = 0) ∧
      ∀ (γ : InverseTemperature) (mn : LevelInterval) (xy : OrderedEndpoints),
        ∃ hY : MemLp (fun ω => ySd (fun r => B r ω) γ mn xy) 2 P,
          HasSum (fun k => γ.1 ^ k • sdChaosTerm P k (I k) mn xy (hK k mn xy))
            (hY.toLp (fun ω => ySd (fun r => B r ω) γ mn xy)) ∧
          Integrable (fun ω => ySd (fun r => B r ω) γ mn xy ^ 2) P ∧
          Summable (fun k => γ.1 ^ (2 * k) *
            ∫ ω, (sdChaosTerm P k (I k) mn xy (hK k mn xy) : Ω → ℝ) ω ^ 2 ∂P) ∧
          ((∫ ω, ySd (fun r => B r ω) γ mn xy ^ 2 ∂P) =
            ∑' k, γ.1 ^ (2 * k) *
              ∫ ω, (sdChaosTerm P k (I k) mn xy (hK k mn xy) : Ω → ℝ) ω ^ 2 ∂P) ∧
          ∃ M : ℝ, 0 ≤ M ∧
            (∀ (j : Set.Icc mn.1.1 mn.1.2) (u : ℝ≥0),
              (u : ℝ) ≤ xy.1.2 - xy.1.1 →
                Integrable (fun ω => ySdForward B γ mn j xy.1.1 u ω ^ 2) P ∧
                (∫ ω, ySdForward B γ mn j xy.1.1 u ω ^ 2 ∂P) ≤ M) ∧
            ∀ k : ℕ,
              Integrable (fun ω =>
                sdChaosRemainder P B γ mn xy I (fun l => hK l mn xy) k ω ^ 2) P ∧
              (∫ ω, sdChaosRemainder P B γ mn xy I (fun l => hK l mn xy) k ω ^ 2 ∂P) ≤
                M * (γ.1 ^ 2 * ((mn.1.2 - mn.1.1 : ℝ) + 1) *
                  (xy.1.2 - xy.1.1)) ^ k / (k.factorial : ℝ) :=
by
  -- Fix the common row noise and all of its integral orders before the endpoints.
  obtain ⟨W, hW, hrow, ⟨I⟩⟩ := Picard.exists_row_integrals P B hB hindep
  choose hK _ hKsq using ChaosBound.kernel_memLp
  let : SigmaFinite sdNoiseMeasure := by unfold sdNoiseMeasure; infer_instance
  have horth (k j : ℕ) (hne : k ≠ j) (mn : LevelInterval) (xy : OrderedEndpoints) :=
    MultipleIntegral.integral_mul_eq_zero_of_ne_core sdNoiseMeasure ChaosBound.sd_noise_atomless
      P W hW k j hne (I k).1 (I j).1 (I k).2.2 (I j).2.2
      ((hK k mn xy).toLp _) ((hK j mn xy).toLp _)
  refine ⟨W, hW, ChaosBound.sd_noise_atomless, hrow, I, hK, ?_, ?_, ?_, ?_, horth, ?_⟩
  · exact fun mn xy => Picard.term_zero_order P W (I 0) mn xy (hK 0 mn xy)
  · exact fun mn x k hk => Picard.term_zero_length P W k (I k) hk mn x (hK k mn _)
  · intro k mn xy
    obtain ⟨hsq, heq⟩ := ChaosBound.term_sq_integral P W k (I k) mn xy (hK k mn xy)
    exact ⟨hsq, hKsq k mn xy, heq⟩
  · intro k m xy
    obtain ⟨hsq, heq⟩ := ChaosBound.term_sq_integral P W k (I k) ⟨(m, m), le_rfl⟩ xy
      (hK k ⟨(m, m), le_rfl⟩ xy)
    exact ⟨hsq, heq.trans (ChaosBound.kernel_boundary_mass.1 k m xy).2⟩
  · intro γ mn xy
    obtain ⟨hY, hYsq, _⟩ := ySd_l2_bound_impl P B hBmeas hB hindep γ mn xy
    let T : ℝ≥0 := ⟨xy.1.2 - xy.1.1, sub_nonneg.mpr xy.2⟩
    let M := Real.exp (γ.1 ^ 2 * (T : ℝ))
    let A := γ.1 ^ 2 * ((mn.1.2 - mn.1.1 : ℝ) + 1) * (T : ℝ)
    let Y := hY.toLp (fun ω => ySd (fun r => B r ω) γ mn xy)
    let v (k : ℕ) := γ.1 ^ k • sdChaosTerm P k (I k) mn xy (hK k mn xy)
    have hxy : (⟨(xy.1.1, xy.1.1 + (T : ℝ)), le_add_of_nonneg_right T.2⟩ : OrderedEndpoints)
        = xy := Subtype.ext (Prod.ext rfl (by
          change xy.1.1 + (xy.1.2 - xy.1.1) = xy.1.2
          ring))
    -- The repeated Itô isometries yield the finite-prefix squared error bound.
    have hR (k : ℕ) :
        Integrable (fun ω => sdChaosRemainder P B γ mn xy I (fun l => hK l mn xy) k ω ^ 2) P ∧
        (∫ ω, sdChaosRemainder P B γ mn xy I (fun l => hK l mn xy) k ω ^ 2 ∂P) ≤
          M * A ^ k / (k.factorial : ℝ) := by
      have h := Picard.remainder_sq_bound P B hBmeas hB hindep γ xy.1.1 T hrow I hK k mn T le_rfl
      dsimp only at h
      rw [hxy] at h
      exact h
    have horth' (k j : ℕ) (hne : k ≠ j) : inner ℝ (v k) (v j) = 0 := by
      have h := (horth k j hne mn xy).2
      change (∫ ω, sdChaosTerm P k (I k) mn xy (hK k mn xy) ω *
        sdChaosTerm P j (I j) mn xy (hK j mn xy) ω ∂P) = 0 at h
      dsimp only [v]
      rw [real_inner_smul_left, real_inner_smul_right,
        (real_L2_inner_eq_integral_mul _ _).2, h, mul_zero, mul_zero]
    have hA : 0 ≤ A := by
      have hmn : (mn.1.1 : ℝ) ≤ mn.1.2 := Int.cast_le.mpr mn.2
      dsimp only [A]
      exact mul_nonneg (mul_nonneg (sq_nonneg _) (by linarith only [hmn])) T.2
    have hrem (k : ℕ) : ‖Y - ∑ i ∈ Finset.range k, v i‖ ^ 2 ≤ M * A ^ k / (k.factorial : ℝ) :=
      (Picard.integral_remainder_sq P B γ mn xy I (fun l => hK l mn xy) hY k).2 ▸ (hR k).2
    obtain ⟨hSum, hvar⟩ := Picard.hasSum_and_variance_of_factorial_remainder Y v M A
      (Real.exp_nonneg _) hA horth' hrem
    -- Compute the variance of every weighted term in the same L² classes.
    have hvarTerm (k : ℕ) : ‖v k‖ ^ 2 = γ.1 ^ (2 * k) *
          ∫ ω, (sdChaosTerm P k (I k) mn xy (hK k mn xy) : Ω → ℝ) ω ^ 2 ∂P := by
      have h := (real_L2_inner_eq_integral_mul
        (sdChaosTerm P k (I k) mn xy (hK k mn xy))
        (sdChaosTerm P k (I k) mn xy (hK k mn xy))).2
      rw [real_inner_self_eq_norm_sq] at h
      simp only [← sq] at h
      rw [show v k = γ.1 ^ k • sdChaosTerm P k (I k) mn xy (hK k mn xy) from rfl,
        norm_smul, mul_pow, h, Real.norm_eq_abs, sq_abs, ← pow_mul, Nat.mul_comm k 2]
    have hvarY : ‖Y‖ ^ 2 = ∫ ω, ySd (fun r => B r ω) γ mn xy ^ 2 ∂P := by
      have h := (real_L2_inner_eq_integral_mul Y Y).2
      rw [real_inner_self_eq_norm_sq] at h
      refine h.trans (integral_congr_ae ?_)
      filter_upwards [hY.coeFn_toLp] with ω hω
      change Y ω = _ at hω
      rw [hω, sq]
    simp only [hvarTerm, hvarY] at hvar
    refine ⟨hY, hSum, hYsq, hvar.summable, hvar.tsum_eq.symm, M, Real.exp_nonneg _, ?_, ?_⟩
    · exact fun j u hu =>
        Picard.forward_second_moment_le P B hBmeas hB hindep γ mn xy.1.1 T j u hu
    · exact hR

end KPZHorizon

end
