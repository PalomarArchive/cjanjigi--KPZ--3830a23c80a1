module

public import KPZErgodicity.Main.BackwardPolymer.WindowLaw
public import KPZErgodicity.Main.GreenReconstruction.ReconstructionAdditivity

@[expose] public section

open MeasureTheory Filter

namespace KPZErgodicity

private theorem cocycle_mesh_sum (b : (ℝ × ℝ) → (ℝ × ℝ) → ℝ)
    (hadd : ∀ a c d, b a c + b c d = b a d) :
    ∀ (n : ℕ) (p : Fin (n + 1) → ℝ × ℝ),
      (∑ i : Fin n, b (p i.succ) (p i.castSucc)) = b (p (Fin.last n)) (p 0) := by
  intro n
  induction n with
  | zero =>
    intro p
    have h := hadd (p 0) (p 0) (p 0)
    simp only [Finset.univ_eq_empty, Finset.sum_empty, Fin.last_zero]
    linarith
  | succ n ih =>
    intro p
    rw [Fin.sum_univ_succ]
    have hs := ih (fun i => p i.succ)
    simp only [Fin.succ_zero_eq_one, Fin.succ_castSucc, Fin.succ_last] at hs ⊢
    rw [hs]
    simpa only [Fin.castSucc_zero, Nat.succ_eq_add_one] using
      (add_comm (b (p 1) (p 0)) (b (p (Fin.last (n + 1))) (p 1))).trans
        (hadd _ _ _)

/-- `backward-mesh-telescope`: the definitions `backwardPolymerMeshDensity` and
`backwardPolymerDensity` telescope on the common event of
`original_noise_busemann_additivity`, including the empty mesh. -/
theorem backwardPolymer_meshDensity_telescope_ae
    (P : Measure HermiteSobolev.HDual)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (B : HermiteSobolev.HDual → SignedCocycle)
    (hB : is_original_noise_busemann P W Z B) :
    ∀ᵐ ω ∂HermiteSobolev.completedMeasure P,
      ∀ (lam : ℝ) (sig : BusemannSign) (t y : ℝ)
        (n : ℕ) (τ : Fin (n + 1) → Set.Iic t) (hτ : StrictMono τ),
        (τ (Fin.last n)).1 = t → ∀ u : Fin n → ℝ,
        backwardPolymerMeshDensity (Z ω) (B ω) lam sig t y n τ hτ u =
          (∏ i : Fin n, GreensCDRP.sheGreen (Z ω) 1
            ⟨((τ i.castSucc).1, Fin.snoc (α := fun _ => ℝ) u y i.castSucc,
              (τ i.succ).1, Fin.snoc (α := fun _ => ℝ) u y i.succ),
              hτ (Fin.castSucc_lt_succ (i := i))⟩) *
          Real.exp (B ω lam sig
            (((t, y)), ((τ 0).1, Fin.snoc (α := fun _ => ℝ) u y 0))) := by
  classical
  filter_upwards [original_noise_busemann_additivity P W Z B hB] with ω hω
  intro lam sig t y n τ hτ hend u
  -- Additivity telescopes the reversed increments, including the diagonal case.
  let p : Fin (n + 1) → ℝ × ℝ := fun i => ((τ i).1, Fin.snoc (α := fun _ => ℝ) u y i)
  have hadd : ∀ a c d : ℝ × ℝ,
      B ω lam sig (a, c) + B ω lam sig (c, d) = B ω lam sig (a, d) := by
    rintro ⟨r, x⟩ ⟨s, v⟩ ⟨q, z⟩
    exact hω lam sig r x s v q z
  have hsum := cocycle_mesh_sum (fun a c => B ω lam sig (a, c)) hadd n p
  have hp : p (Fin.last n) = (t, y) := by
    simp [p, hend]
  rw [hp] at hsum
  -- Unfold the densities, separate the factors, and exponentiate the sum.
  simp only [backwardPolymerMeshDensity, backwardPolymerDensity, signedRecoveryIntegrand,
    Finset.prod_mul_distrib, ← Real.exp_sum]
  rw [hsum]

end KPZErgodicity
