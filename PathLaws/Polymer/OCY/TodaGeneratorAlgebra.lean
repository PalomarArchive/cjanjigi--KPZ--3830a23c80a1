module

public import PathLaws.Polymer.OCY.TodaGroundState

@[expose] public section

/-! # Ground-state conjugation of the Toda operator

Sources: Corwin–Hammond, `Neilprop`, `e.QTLHgen`, and `genthsec`;
O'Connell, `gmy`(1), and the eigenvalue equation following `ior` and `i1`.
The killed operator is always written as a local literal formula.
-/

open Set
open scoped ContDiff Topology

namespace PathLaws.Polymer.OCY

/-- O'Connell, the eigenvalue equation following `ior` and `i1`: every
guarded zero-drift Whittaker witness is smooth, positive, and annihilated
by the Toda Hamiltonian. -/
theorem whittaker_values_ground_state (N : ℕ) (ψ : TodaState N → ℝ)
    (hψ : ∀ x, whittaker_value N x (ψ x)) :
    ContDiff ℝ ∞ ψ ∧ (∀ x, 0 < ψ x) ∧
      ∀ x, (∑ i : Fin (N + 1), fderiv ℝ
        (fun y => fderiv ℝ ψ y (Pi.single i 1)) x (Pi.single i 1)) -
          2 * (∑ i : Fin N, Real.exp (x i.succ - x i.castSucc)) * ψ x = 0 := by
  -- Pointwise uniqueness identifies the given values with the accepted ground state.
  obtain ⟨Ψ, hs, hΨ, hz⟩ := exists_smooth_whittaker_ground_state N
  have heq : ψ = Ψ := funext fun x =>
    (existsUnique_whittaker_value N x).unique (hψ x) (hΨ x)
  exact ⟨heq ▸ hs, fun x => (hψ x).2.1, heq ▸ hz⟩

private theorem diagonal_second_derivative_mul {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ψ f : E → ℝ) (hψ : ContDiff ℝ 2 ψ) (hf : ContDiff ℝ 2 f) (x v : E) :
    fderiv ℝ (fun y => fderiv ℝ (fun z => ψ z * f z) y v) x v =
      f x * fderiv ℝ (fun y => fderiv ℝ ψ y v) x v +
        2 * fderiv ℝ ψ x v * fderiv ℝ f x v +
          ψ x * fderiv ℝ (fun y => fderiv ℝ f y v) x v := by
  -- The fixed-direction first derivatives are C¹, so the second product rule applies.
  have hdψ : ContDiff ℝ 1 (fun y => fderiv ℝ ψ y v) :=
    (hψ.fderiv_right (by norm_num)).clm_apply contDiff_const
  have hdf : ContDiff ℝ 1 (fun y => fderiv ℝ f y v) :=
    (hf.fderiv_right (by norm_num)).clm_apply contDiff_const
  have hd (y) : fderiv ℝ (fun z => ψ z * f z) y v =
      ψ y * fderiv ℝ f y v + f y * fderiv ℝ ψ y v := by
    rw [fderiv_fun_mul (hψ.differentiable (by norm_num) y)
      (hf.differentiable (by norm_num) y)]
    rfl
  simp_rw [hd]
  rw [fderiv_fun_add (f := fun y => ψ y * fderiv ℝ f y v)
    (g := fun y => f y * fderiv ℝ ψ y v)
    ((hψ.differentiable (by norm_num) x).mul (hdf.differentiable (by norm_num) x))
    ((hf.differentiable (by norm_num) x).mul (hdψ.differentiable (by norm_num) x)),
    fderiv_fun_mul (hψ.differentiable (by norm_num) x)
      (hdf.differentiable (by norm_num) x),
    fderiv_fun_mul (hf.differentiable (by norm_num) x)
      (hdψ.differentiable (by norm_num) x)]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

/-- Corwin–Hammond, `Neilprop`, `e.QTLHgen`, and `genthsec`, and O'Connell,
`gmy`(1): conjugating the killed half-Laplacian by a guarded Whittaker witness
gives the Toda generator on every C² function. -/
theorem toda_ground_state_conjugation (N : ℕ) (ψ f : TodaState N → ℝ)
    (hψ : ∀ x, whittaker_value N x (ψ x)) (hf : ContDiff ℝ 2 f)
    (x : TodaState N) :
    let L := fun (g : TodaState N → ℝ) (z : TodaState N) =>
      (1 / 2 : ℝ) * (∑ i : Fin (N + 1),
        fderiv ℝ (fun y => fderiv ℝ g y (Pi.single i 1)) z (Pi.single i 1)) -
          (∑ i : Fin N, Real.exp (z i.succ - z i.castSucc)) * g z
    toda_generator_value N ψ f x (L (fun y => ψ y * f y) x / ψ x) := by
  obtain ⟨hs, hp, hz⟩ := whittaker_values_ground_state N ψ hψ
  have hs₂ : ContDiff ℝ 2 ψ := hs.of_le (by norm_num)
  refine ⟨hs.of_le (by norm_num), hf, hp x, ?_⟩
  dsimp only
  -- Sum the diagonal product rule, keeping the mixed derivative sum explicit.
  have hsum : (∑ i : Fin (N + 1), fderiv ℝ
      (fun y => fderiv ℝ (fun z => ψ z * f z) y (Pi.single i 1)) x (Pi.single i 1)) =
      f x * (∑ i : Fin (N + 1), fderiv ℝ
        (fun y => fderiv ℝ ψ y (Pi.single i 1)) x (Pi.single i 1)) +
      2 * (∑ i : Fin (N + 1),
        fderiv ℝ ψ x (Pi.single i 1) * fderiv ℝ f x (Pi.single i 1)) +
      ψ x * (∑ i : Fin (N + 1), fderiv ℝ
        (fun y => fderiv ℝ f y (Pi.single i 1)) x (Pi.single i 1)) := by
    simp_rw [diagonal_second_derivative_mul ψ f hs₂ hf,
      Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  -- The ground-state equation removes f times the killed operator on ψ.
  have hnum : (1 / 2 : ℝ) * (∑ i : Fin (N + 1), fderiv ℝ
      (fun y => fderiv ℝ (fun z => ψ z * f z) y (Pi.single i 1)) x (Pi.single i 1)) -
      (∑ i : Fin N, Real.exp (x i.succ - x i.castSucc)) * (ψ x * f x) =
      ψ x * ((1 / 2 : ℝ) * (∑ i : Fin (N + 1), fderiv ℝ
        (fun y => fderiv ℝ f y (Pi.single i 1)) x (Pi.single i 1))) +
      ∑ i : Fin (N + 1),
        fderiv ℝ ψ x (Pi.single i 1) * fderiv ℝ f x (Pi.single i 1) := by
    rw [hsum, sub_eq_zero.mp (hz x)]
    ring
  rw [hnum]
  -- Positivity licenses division; the factor two cancels the half-Laplacian.
  have hcross : (∑ i : Fin (N + 1),
      (fderiv ℝ ψ x (Pi.single i 1) / ψ x) * fderiv ℝ f x (Pi.single i 1)) =
      (∑ i : Fin (N + 1),
        fderiv ℝ ψ x (Pi.single i 1) * fderiv ℝ f x (Pi.single i 1)) / ψ x := by
    simp_rw [div_mul_eq_mul_div, Finset.sum_div]
  rw [hcross, add_div, mul_div_cancel_left₀ _ (ne_of_gt (hp x))]

/-- Corwin–Hammond, `genthsec` and `e.QTLHgen`: for a compactly supported C²
test function, the killed numerator in the ground-state transform is continuous
and compactly supported. It can therefore serve as the later Itô integrand. -/
theorem toda_killed_numerator_continuous_compactSupport (N : ℕ)
    (ψ f : TodaState N → ℝ) (hψ : ∀ x, whittaker_value N x (ψ x))
    (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f) :
    let L := fun (g : TodaState N → ℝ) (x : TodaState N) =>
      (1 / 2 : ℝ) * (∑ i : Fin (N + 1),
        fderiv ℝ (fun y => fderiv ℝ g y (Pi.single i 1)) x (Pi.single i 1)) -
          (∑ i : Fin N, Real.exp (x i.succ - x i.castSucc)) * g x
    Continuous (fun x => L (fun y => ψ y * f y) x) ∧
      HasCompactSupport (fun x => L (fun y => ψ y * f y) x) := by
  have hs := (whittaker_values_ground_state N ψ hψ).1
  let g : TodaState N → ℝ := fun y => ψ y * f y
  have hg : ContDiff ℝ 2 g := (hs.of_le (by norm_num)).mul hf
  have hgc : HasCompactSupport g := hfc.mul_left
  -- Two fixed-direction derivatives of the product are continuous and retain support.
  have hd (i : Fin (N + 1)) : ContDiff ℝ 1 (fun y => fderiv ℝ g y (Pi.single i 1)) :=
    (hg.fderiv_right (by norm_num)).clm_apply contDiff_const
  have hdd (i : Fin (N + 1)) : Continuous (fun x =>
      fderiv ℝ (fun y => fderiv ℝ g y (Pi.single i 1)) x (Pi.single i 1)) :=
    (((hd i).fderiv_right (m := 0) (by norm_num)).clm_apply contDiff_const).continuous
  have hddc (i : Fin (N + 1)) : HasCompactSupport (fun x =>
      fderiv ℝ (fun y => fderiv ℝ g y (Pi.single i 1)) x (Pi.single i 1)) :=
    (hgc.fderiv_apply ℝ (Pi.single i 1)).fderiv_apply ℝ (Pi.single i 1)
  have hV : Continuous (fun x : TodaState N =>
      ∑ i : Fin N, Real.exp (x i.succ - x i.castSucc)) := by
    apply continuous_finsetSum
    intro i _
    exact ((continuous_apply i.succ).sub (continuous_apply i.castSucc)).rexp
  constructor
  · exact (continuous_const.mul (continuous_finsetSum Finset.univ fun i _ => hdd i)).sub
      (hV.mul hg.continuous)
  · have hsum : HasCompactSupport (fun x => ∑ i : Fin (N + 1),
        fderiv ℝ (fun y => fderiv ℝ g y (Pi.single i 1)) x (Pi.single i 1)) := by
      simpa only [← Finset.sum_fn] using
        (HasCompactSupport.finset_sum (s := Finset.univ) (fun i _ => hddc i))
    exact hsum.mul_left.sub hgc.mul_left

end PathLaws.Polymer.OCY

end
