module

public import PathLaws.Polymer.OCY.TodaBackwardCutoffTest
public import PathLaws.Polymer.OCY.TodaWeightedBackwardGradient

@[expose] public section

/-! # Cutoff commutators for the finite-start Toda row lift -/

open MeasureTheory ProbabilityTheory
open scoped NNReal ContDiff

namespace PathLaws.Polymer.OCY

/-- The commutator in `exists_toda_row_link_backward_cutoff_identity` vanishes
where the cutoff's first and second directional derivatives vanish. -/
theorem toda_row_link_backward_cutoff_commutator_eq_zero (n : ℕ)
    (ψ : TodaState n → ℝ) (χ u : TodaState (n + 1) × TodaState n → ℝ)
    (z : TodaState (n + 1) × TodaState n)
    (h₁ : fderiv ℝ χ z = 0)
    (h₂ : ∀ v, fderiv ℝ (fun q => fderiv ℝ χ q v) z = 0) :
    let U := TodaState (n + 1)
    let V := TodaState n
    let X := fun j : Fin (n + 2) => ((Pi.single j 1 : U), (0 : V))
    let Y := fun i : Fin (n + 1) => ((0 : U), (Pi.single i 1 : V))
    let b := fun (p : U × V) (i : Fin (n + 1)) => Real.exp (p.1 i.succ - p.2 i)
    let d : U × V → U := fun p => (Fin.snoc (b p) 0 : U) - Fin.cons 0 (b p)
    let γ := fun (y : V) (i : Fin (n + 1)) => fderiv ℝ ψ y (Pi.single i 1) / ψ y
    let G := fun (g : U × V → ℝ) (p : U × V) =>
      (1 / 2 : ℝ) * ((∑ j, fderiv ℝ (fun q => fderiv ℝ g q (X j)) p (X j)) +
        ∑ i, fderiv ℝ (fun q => fderiv ℝ g q (Y i)) p (Y i)) +
      (∑ i, fderiv ℝ (fun q => fderiv ℝ g q (X i.castSucc)) p (Y i)) +
      (∑ j, d p j * fderiv ℝ g p (X j)) +
      ∑ i, γ p.2 i * (fderiv ℝ g p (Y i) + fderiv ℝ g p (X i.castSucc))
    u z * G χ z +
      (∑ j, fderiv ℝ χ z (X j) * fderiv ℝ u z (X j)) +
      (∑ i, fderiv ℝ χ z (Y i) * fderiv ℝ u z (Y i)) +
      ∑ i, (fderiv ℝ χ z (X i.castSucc) * fderiv ℝ u z (Y i) +
        fderiv ℝ χ z (Y i) * fderiv ℝ u z (X i.castSucc)) = 0 := by
  -- Every generator and product-rule term contains a vanishing cutoff derivative.
  intro U V X Y b d γ G
  have h₂' (v w : U × V) : fderiv ℝ (fun q => fderiv ℝ χ q v) z w = 0 := by
    rw [h₂ v]
    exact zero_apply w
  have hx : (∑ j, fderiv ℝ (fun q => fderiv ℝ χ q (X j)) z (X j)) = 0 :=
    Finset.sum_eq_zero fun j _ => h₂' (X j) (X j)
  have hy : (∑ i, fderiv ℝ (fun q => fderiv ℝ χ q (Y i)) z (Y i)) = 0 :=
    Finset.sum_eq_zero fun i _ => h₂' (Y i) (Y i)
  have hm : (∑ i, fderiv ℝ (fun q => fderiv ℝ χ q (X i.castSucc)) z (Y i)) = 0 :=
    Finset.sum_eq_zero fun i _ => h₂' (X i.castSucc) (Y i)
  dsimp only [G]
  rw [hx, hy, hm]
  simp only [h₁, zero_apply, Finset.sum_const_zero, mul_zero, zero_mul, add_zero]


/-- The row drift coefficients in `exists_toda_row_link_backward_cutoff_identity`
are bounded by the exponential of the sum of the two row norms. -/
theorem toda_row_link_drift_exp_bound (n : ℕ)
    (z : TodaState (n + 1) × TodaState n) :
    let b := fun i : Fin (n + 1) => Real.exp (z.1 i.succ - z.2 i)
    (∀ i, b i ≤ Real.exp (‖z.1‖ + ‖z.2‖)) ∧
    ∀ j : Fin (n + 2),
      |((Fin.snoc b 0 : TodaState (n + 1)) - (Fin.cons 0 b : TodaState (n + 1))) j| ≤
        2 * Real.exp (‖z.1‖ + ‖z.2‖) := by
  intro b
  -- Each exponential uses one coordinate from each row.
  have hb (i : Fin (n + 1)) : b i ≤ Real.exp (‖z.1‖ + ‖z.2‖) := by
    apply Real.exp_le_exp.mpr
    have hx : |z.1 i.succ| ≤ ‖z.1‖ := by
      simpa only [Real.norm_eq_abs] using norm_le_pi_norm z.1 i.succ
    have hy : |z.2 i| ≤ ‖z.2‖ := by
      simpa only [Real.norm_eq_abs] using norm_le_pi_norm z.2 i
    linarith [le_abs_self (z.1 i.succ), neg_abs_le (z.2 i)]
  refine ⟨hb, ?_⟩
  intro j
  let E := Real.exp (‖z.1‖ + ‖z.2‖)
  have hE : 0 ≤ E := Real.exp_nonneg _
  -- Each boundary-padded row is bounded by the same exponential.
  have hs : |(Fin.snoc b 0 : TodaState (n + 1)) j| ≤ E := by
    cases j using Fin.lastCases with
    | last => simpa only [Fin.snoc_last, abs_zero] using hE
    | cast i =>
      simpa only [Fin.snoc_castSucc, abs_of_nonneg (Real.exp_nonneg _), b, E] using hb i
  have hc : |(Fin.cons 0 b : TodaState (n + 1)) j| ≤ E := by
    cases j using Fin.cases with
    | zero => simpa only [Fin.cons_zero, abs_zero] using hE
    | succ i =>
      simpa only [Fin.cons_succ, abs_of_nonneg (Real.exp_nonneg _), b, E] using hb i
  change |(Fin.snoc b 0 : TodaState (n + 1)) j - (Fin.cons 0 b : TodaState (n + 1)) j| ≤ 2 * E
  calc
    _ ≤ |(Fin.snoc b 0 : TodaState (n + 1)) j| + |(Fin.cons 0 b : TodaState (n + 1)) j| :=
      abs_sub _ _
    _ ≤ E + E := add_le_add hs hc
    _ = 2 * E := by ring


/-- The Whittaker weight cancels the logarithmic derivative in the generator of
`exists_toda_row_link_backward_cutoff_identity`; its remaining derivative is
controlled by `whittaker_values_exp_growth`. -/
theorem toda_row_link_weighted_log_derivative_bound (n : ℕ) :
    let ψ := Classical.choose (exists_finite_start_toda_row_lift_stopped_mesh n)
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (y : TodaState n) (i : Fin (n + 1)),
      |ψ y * (fderiv ℝ ψ y (Pi.single i 1) / ψ y)| ≤ D * Real.exp ‖y‖ := by
  intro ψ
  obtain ⟨D, hD, hgrowth⟩ := whittaker_values_exp_growth n
  have hv := (Classical.choose_spec (exists_finite_start_toda_row_lift_stopped_mesh n)).2.1
  refine ⟨D, hD, ?_⟩
  intro y i
  -- Positivity removes the denominator before estimating the derivative.
  have hψ : ψ y ≠ 0 := ne_of_gt (hv y).2.1
  have hc : ψ y * (fderiv ℝ ψ y (Pi.single i 1) / ψ y) =
      fderiv ℝ ψ y (Pi.single i 1) := by field_simp
  rw [hc]
  -- The coordinate direction has norm one in the supremum norm.
  calc
    _ = ‖fderiv ℝ ψ y (Pi.single i 1)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖fderiv ℝ ψ y‖ * ‖(Pi.single i 1 : TodaState n)‖ :=
      (fderiv ℝ ψ y).le_opNorm _
    _ = ‖fderiv ℝ ψ y‖ := by simp only [Pi.norm_single, norm_one, mul_one]
    _ ≤ D * Real.exp ‖y‖ := (hgrowth ψ hv y).2


/-- The actual backward test in `exists_toda_row_link_backward_cutoff_identity`
has a uniform value bound and a Whittaker-weighted gradient bound, by
`toda_row_lift_weighted_backward_gradient_bound` and the equality of kernels. -/
theorem toda_row_link_backward_value_gradient_bounds (n : ℕ)
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun u w => w u) W.toMeasure)
    (f : TodaState (n + 1) × TodaState n → ℝ)
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) :
    let ψ := Classical.choose (exists_finite_start_toda_row_lift_stopped_mesh n)
    let P := Classical.choose (exists_finite_start_toda_row_lift_joint_dynkin n W hW)
    ∃ C D : ℝ, 0 ≤ C ∧ 0 ≤ D ∧ ∀ (t : ℝ≥0) z,
      Integrable f (P t z) ∧ |∫ y, f y ∂P t z| ≤ C ∧
      ψ z.2 * ‖fderiv ℝ (fun x => ∫ y, f y ∂P t x) z‖ ≤ D * Real.exp ‖z.2‖ := by
  intro ψ P
  -- Transfer both estimates along the equality of the two chosen kernels.
  obtain ⟨C, hC, hval⟩ := toda_row_lift_backward_test_uniform_bound n W hW f
    (hf.of_le (by simp)) hfc
  obtain ⟨D, hD, hgrad⟩ := toda_row_lift_weighted_backward_gradient_bound n W hW f hf hfc
  have hk := toda_row_lift_forward_backward_kernel_eq n W hW
  refine ⟨C, D, hC, hD, ?_⟩
  intro t z
  dsimp only [P]
  rw [hk]
  refine ⟨(hval t z).1, (hval t z).2, ?_⟩
  -- The nonnegative value term can be dropped from the weighted sum.
  have hp : 0 ≤ ψ z.2 := ((Classical.choose_spec
    (exists_finite_start_toda_row_lift_stopped_mesh n)).2.1 z.2).2.1.le
  have h := (hgrad t z).2
  have hz := mul_nonneg hp (abs_nonneg (∫ y, f y ∂(Classical.choose
    (toda_row_lift_joint_semigroup_dynkin n W hW)) t z))
  rw [mul_add] at h
  linarith only [h, hz]


/-- The first and mixed directional cutoff derivatives in
`exists_toda_row_link_backward_cutoff_identity` are bounded by the norms of
its first and second Fréchet derivatives. -/
theorem toda_cutoff_directional_derivative_bounds {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (χ : E → ℝ)
    (hχ : ContDiff ℝ 2 χ) (z v w : E) :
    |fderiv ℝ χ z v| ≤ ‖fderiv ℝ χ z‖ * ‖v‖ ∧
    |fderiv ℝ (fun q => fderiv ℝ χ q v) z w| ≤
      ‖fderiv ℝ (fderiv ℝ χ) z‖ * ‖w‖ * ‖v‖ := by
  -- The first directional derivative is evaluation of the differential.
  constructor
  · simpa only [Real.norm_eq_abs] using (fderiv ℝ χ z).le_opNorm v
  · -- Differentiate evaluation at the fixed first direction, then apply both operator bounds.
    have hd : DifferentiableAt ℝ (fderiv ℝ χ) z :=
      ((hχ.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) z)
    have he : fderiv ℝ (fun q => fderiv ℝ χ q v) z w =
        fderiv ℝ (fderiv ℝ χ) z w v := by
      rw [fderiv_clm_apply hd (differentiableAt_const v)]
      simp only [add_apply, ContinuousLinearMap.comp_apply, fderiv_const_apply,
        zero_apply, map_zero, zero_add, ContinuousLinearMap.flip_apply]
    rw [he, ← Real.norm_eq_abs]
    calc
      _ ≤ ‖fderiv ℝ (fderiv ℝ χ) z w‖ * ‖v‖ :=
        (fderiv ℝ (fderiv ℝ χ) z w).le_opNorm v
      _ ≤ (‖fderiv ℝ (fderiv ℝ χ) z‖ * ‖w‖) * ‖v‖ :=
        mul_le_mul_of_nonneg_right ((fderiv ℝ (fderiv ℝ χ) z).le_opNorm w) (norm_nonneg v)


/-- Vanishing of the second cutoff jet forces every mixed directional
jet in `exists_toda_row_link_backward_cutoff_identity` to vanish. -/
theorem toda_cutoff_directional_derivatives_eq_zero {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (χ : E → ℝ)
    (hχ : ContDiff ℝ 2 χ) (z : E)
    (h₂ : fderiv ℝ (fderiv ℝ χ) z = 0) :
    ∀ v, fderiv ℝ (fun q => fderiv ℝ χ q v) z = 0 := by
  -- Differentiate evaluation at a fixed direction and use the vanishing Hessian.
  intro v
  have hd : DifferentiableAt ℝ (fderiv ℝ χ) z :=
    (hχ.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) z
  rw [fderiv_clm_apply hd (differentiableAt_const v), h₂]
  ext w
  simp only [zero_apply, add_apply, ContinuousLinearMap.comp_apply, fderiv_const_apply,
    map_zero, zero_add, ContinuousLinearMap.flip_apply]


/-- The coordinate directions in `exists_toda_row_link_backward_cutoff_identity`
have unit norm in the product supremum norm. -/
theorem toda_row_link_coordinate_direction_norms (n : ℕ) :
    (∀ j : Fin (n + 2), ‖((Pi.single j 1 : TodaState (n + 1)),
      (0 : TodaState n))‖ = 1) ∧
    (∀ i : Fin (n + 1), ‖((0 : TodaState (n + 1)),
      (Pi.single i 1 : TodaState n))‖ = 1) := by
  -- Each direction has one unit coordinate and a zero row.
  constructor
  · intro j
    simp only [Prod.norm_def, Pi.norm_single, norm_one, norm_zero, max_eq_left zero_le_one]
  · intro i
    simp only [Prod.norm_def, Pi.norm_single, norm_one, norm_zero, max_eq_right zero_le_one]

/-- The cutoff commutator in `exists_toda_row_link_backward_cutoff_identity`
(O'Connell Proposition 8.1) vanishes on the inner ball and has a uniform
Whittaker-weighted exponential bound on its complement. -/
theorem toda_row_link_weighted_backward_cutoff_commutator_bound (n : ℕ)
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun u w => w u) W.toMeasure)
    (f : TodaState (n + 1) × TodaState n → ℝ)
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) (M : ℝ) (hM : 0 < M) :
    let ψ := Classical.choose (exists_finite_start_toda_row_lift_stopped_mesh n)
    let P := Classical.choose (exists_finite_start_toda_row_lift_joint_dynkin n W hW)
    let U := TodaState (n + 1)
    let V := TodaState n
    let X := fun j : Fin (n + 2) => ((Pi.single j 1 : U), (0 : V))
    let Y := fun i : Fin (n + 1) => ((0 : U), (Pi.single i 1 : V))
    let b := fun (p : U × V) (i : Fin (n + 1)) => Real.exp (p.1 i.succ - p.2 i)
    let d : U × V → U := fun p => (Fin.snoc (b p) 0 : U) - Fin.cons 0 (b p)
    let γ := fun (y : V) (i : Fin (n + 1)) => fderiv ℝ ψ y (Pi.single i 1) / ψ y
    let G := fun (g : U × V → ℝ) (p : U × V) =>
      (1 / 2 : ℝ) * ((∑ j, fderiv ℝ (fun q => fderiv ℝ g q (X j)) p (X j)) +
        ∑ i, fderiv ℝ (fun q => fderiv ℝ g q (Y i)) p (Y i)) +
      (∑ i, fderiv ℝ (fun q => fderiv ℝ g q (X i.castSucc)) p (Y i)) +
      (∑ j, d p j * fderiv ℝ g p (X j)) +
      ∑ i, γ p.2 i * (fderiv ℝ g p (Y i) + fderiv ℝ g p (X i.castSucc))
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧
      ∀ (r : ℝ) (χ : U × V → ℝ), ContDiff ℝ ∞ χ →
        (∀ z, ‖fderiv ℝ χ z‖ ≤ M ∧ ‖fderiv ℝ (fderiv ℝ χ) z‖ ≤ M) →
        (∀ z, ‖z‖ < r → fderiv ℝ χ z = 0 ∧ fderiv ℝ (fderiv ℝ χ) z = 0) →
        ∀ (T : ℝ≥0) (s : ℝ), s ∈ Set.Icc (0 : ℝ) T → ∀ z,
          let u := fun (p : U × V) => ∫ y, f y ∂P ((T : ℝ) - s).toNNReal p
          let C := u z * G χ z +
            (∑ j, fderiv ℝ χ z (X j) * fderiv ℝ u z (X j)) +
            (∑ i, fderiv ℝ χ z (Y i) * fderiv ℝ u z (Y i)) +
            ∑ i, (fderiv ℝ χ z (X i.castSucc) * fderiv ℝ u z (Y i) +
              fderiv ℝ χ z (Y i) * fderiv ℝ u z (X i.castSucc))
          Integrable f (P ((T : ℝ) - s).toNNReal z) ∧
          (‖z‖ < r → C = 0) ∧
          (r ≤ ‖z‖ → |ψ z.2 * C| ≤ A * Real.exp (B * (‖z.1‖ + ‖z.2‖))) := by
  intro ψ P U V X Y b d γ G
  obtain ⟨C₀, D, hC₀, hD, hu⟩ := toda_row_link_backward_value_gradient_bounds n W hW f hf hfc
  obtain ⟨L, hL, hlog⟩ := toda_row_link_weighted_log_derivative_bound n
  obtain ⟨F, hF, hψ⟩ := whittaker_values_exp_growth n
  have hv := (Classical.choose_spec (exists_finite_start_toda_row_lift_stopped_mesh n)).2.1
  let N : ℝ := (n : ℝ) + 2
  have hN : 0 ≤ N := by dsimp [N]; positivity
  -- Count the two diagonal blocks, the mixed block, and each drift block.
  let K := N * (F * M) + N * (F * M) + N * (2 * F * M) + N * (L * (2 * M))
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  let J := N * (M * D) + N * (M * D) + N * (2 * (M * D))
  have hJ : 0 ≤ J := by dsimp only [J]; positivity
  refine ⟨C₀ * K + J, 2, by positivity, by norm_num, ?_⟩
  intro r χ hχ hjet hzero T s _ z u C
  have ht := hu ((T : ℝ) - s).toNNReal z
  refine ⟨ht.1, ?_, ?_⟩
  · -- On the open ball all directional cutoff jets vanish.
    intro hz
    obtain ⟨h₁, h₂⟩ := hzero z hz
    exact toda_row_link_backward_cutoff_commutator_eq_zero n ψ χ u z h₁
      (toda_cutoff_directional_derivatives_eq_zero χ (hχ.of_le (by simp)) z h₂)
  intro _
  -- Both row norms are nonnegative. The drift contributes at most a second exponential.
  let S := ‖z.1‖ + ‖z.2‖
  let E := Real.exp (2 * S)
  have hexp : Real.exp ‖z.2‖ ≤ E := by
    apply Real.exp_le_exp.mpr
    dsimp only [S]
    linarith only [norm_nonneg z.1, norm_nonneg z.2]
  have hprod : Real.exp ‖z.2‖ * Real.exp S ≤ E := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    dsimp only [S]
    linarith only [norm_nonneg z.1]
  have hp : 0 ≤ ψ z.2 := (hv z.2).2.1.le
  have hw : |ψ z.2| ≤ F * Real.exp ‖z.2‖ := (hψ ψ hv z.2).1
  have hweight : |ψ z.2| ≤ F * E := hw.trans (mul_le_mul_of_nonneg_left hexp hF)
  obtain ⟨hx, hy⟩ := toda_row_link_coordinate_direction_norms n
  have hfirst (v : U × V) (hn : ‖v‖ = 1) : |fderiv ℝ χ z v| ≤ M := by
    simpa only [hn, mul_one] using
      ((toda_cutoff_directional_derivative_bounds χ (hχ.of_le (by simp)) z v v).1.trans
        (mul_le_mul_of_nonneg_right (hjet z).1 (norm_nonneg v)))
  have hsecond (v w : U × V) (hnv : ‖v‖ = 1) (hnw : ‖w‖ = 1) :
      |fderiv ℝ (fun q => fderiv ℝ χ q v) z w| ≤ M := by
    simpa only [hnv, hnw, mul_one] using
      ((toda_cutoff_directional_derivative_bounds χ (hχ.of_le (by simp)) z v w).2.trans
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hjet z).2 (norm_nonneg w)) (norm_nonneg v)))
  -- Bound a coordinate sum by its number of terms times the uniform bound.
  have hsum {k : ℕ} (a : Fin k → ℝ) (m : ℝ) (ha : ∀ i, |a i| ≤ m) :
      |∑ i, a i| ≤ (k : ℝ) * m := by
    calc
      _ ≤ ∑ i, |a i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin k, m := Finset.sum_le_sum fun i _ => ha i
      _ = _ := by simp
  have hblock {k : ℕ} (hk : (k : ℝ) ≤ N) (a : Fin k → ℝ)
      (m : ℝ) (hm : 0 ≤ m) (ha : ∀ i, |ψ z.2 * a i| ≤ m) :
      |ψ z.2 * ∑ i, a i| ≤ N * m := by
    rw [Finset.mul_sum]
    exact (hsum (fun i => ψ z.2 * a i) m ha).trans (mul_le_mul_of_nonneg_right hk hm)
  have hupper : ((n + 2 : ℕ) : ℝ) ≤ N := by simp [N]
  have hlower : ((n + 1 : ℕ) : ℝ) ≤ N := by simp [N]
  have hdiff (v w : U × V) (hnv : ‖v‖ = 1) (hnw : ‖w‖ = 1) :
      |ψ z.2 * fderiv ℝ (fun q => fderiv ℝ χ q v) z w| ≤ F * M * E := by
    rw [abs_mul]
    calc
      _ ≤ (F * E) * M := mul_le_mul hweight (hsecond v w hnv hnw) (abs_nonneg _) (by positivity)
      _ = _ := by ring
  -- The pure and mixed diffusion sums use the same second-jet estimate.
  let xx := fun j => fderiv ℝ (fun q => fderiv ℝ χ q (X j)) z (X j)
  let yy := fun i => fderiv ℝ (fun q => fderiv ℝ χ q (Y i)) z (Y i)
  let xy := fun i : Fin (n + 1) => fderiv ℝ (fun q => fderiv ℝ χ q (X i.castSucc)) z (Y i)
  have hxx := hblock hupper xx (F * M * E) (by dsimp [E]; positivity)
    (fun j => hdiff (X j) (X j) (hx j) (hx j))
  have hyy := hblock hlower yy (F * M * E) (by dsimp [E]; positivity)
    (fun i => hdiff (Y i) (Y i) (hy i) (hy i))
  have hxy := hblock hlower xy (F * M * E) (by dsimp [E]; positivity)
    (fun i => hdiff (X i.castSucc) (Y i) (hx i.castSucc) (hy i))
  let drift := fun j => d z j * fderiv ℝ χ z (X j)
  have hdrift := hblock hupper drift (2 * F * M * E) (by dsimp [E]; positivity) (by
    intro j
    have hd : |d z j| ≤ 2 * Real.exp S := (toda_row_link_drift_exp_bound n z).2 j
    dsimp only [drift]
    rw [abs_mul, abs_mul]
    calc
      _ ≤ (F * Real.exp ‖z.2‖) * ((2 * Real.exp S) * M) :=
        mul_le_mul hw (mul_le_mul hd (hfirst (X j) (hx j)) (abs_nonneg _) (by positivity))
          (by positivity) (by positivity)
      _ = (2 * F * M) * (Real.exp ‖z.2‖ * Real.exp S) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hprod (by positivity))
  -- Cancel the Whittaker denominator before bounding the logarithmic drift.
  let logDrift := fun i : Fin (n + 1) =>
    γ z.2 i * (fderiv ℝ χ z (Y i) + fderiv ℝ χ z (X i.castSucc))
  have hlogDrift := hblock hlower logDrift (L * (2 * M) * E) (by dsimp [E]; positivity) (by
    intro i
    dsimp only [logDrift]
    rw [← mul_assoc, abs_mul]
    have hχsum : |fderiv ℝ χ z (Y i) + fderiv ℝ χ z (X i.castSucc)| ≤ 2 * M :=
      (abs_add_le _ _).trans (by
        rw [two_mul]
        exact add_le_add (hfirst (Y i) (hy i)) (hfirst (X i.castSucc) (hx i.castSucc)))
    calc
      _ ≤ (L * E) * (2 * M) :=
        mul_le_mul ((hlog z.2 i).trans (mul_le_mul_of_nonneg_left hexp hL))
          hχsum (abs_nonneg _) (by positivity)
      _ = _ := by ring)
  -- The weighted generator retains the half coefficient on the two pure sums.
  have hgen : |ψ z.2 * G χ z| ≤ K * E := by
    change |ψ z.2 * ((1 / 2 : ℝ) * ((∑ j, xx j) + ∑ i, yy i) +
      (∑ i, xy i) + (∑ j, drift j) + ∑ i, logDrift i)| ≤ _
    rw [mul_add, mul_add, mul_add, mul_left_comm (ψ z.2) (1 / 2), mul_add, mul_add]
    have hpure := (abs_add_le (ψ z.2 * ∑ j, xx j) (ψ z.2 * ∑ i, yy i)).trans
      (add_le_add hxx hyy)
    have hhalf : |(1 / 2 : ℝ) * (ψ z.2 * ∑ j, xx j) +
        (1 / 2 : ℝ) * (ψ z.2 * ∑ i, yy i)| ≤
        (1 / 2 : ℝ) * (N * (F * M * E) + N * (F * M * E)) := by
      rw [← mul_add, abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (1 / 2 : ℝ))]
      exact mul_le_mul_of_nonneg_left hpure (by norm_num)
    calc
      _ ≤ (1 / 2 : ℝ) * (N * (F * M * E) + N * (F * M * E)) +
          N * (F * M * E) + N * (2 * F * M * E) + N * (L * (2 * M) * E) :=
        (abs_add_le _ _).trans (add_le_add
          ((abs_add_le _ _).trans (add_le_add
            ((abs_add_le _ _).trans (add_le_add hhalf hxy)) hdrift)) hlogDrift)
      _ = _ := by dsimp only [K]; ring
  -- Each product-rule term uses the weighted gradient of the actual backward test.
  have hgrad (v : U × V) (hn : ‖v‖ = 1) : |ψ z.2 * fderiv ℝ u z v| ≤ D * E := by
    have hop : |fderiv ℝ u z v| ≤ ‖fderiv ℝ u z‖ := by
      simpa only [Real.norm_eq_abs, hn, mul_one] using (fderiv ℝ u z).le_opNorm v
    rw [abs_mul, abs_of_nonneg hp]
    exact (mul_le_mul_of_nonneg_left hop hp).trans
      (ht.2.2.trans (mul_le_mul_of_nonneg_left hexp hD))
  let cross := fun (v w : U × V) => fderiv ℝ χ z v * fderiv ℝ u z w
  have hcross (v w : U × V) (hnv : ‖v‖ = 1) (hnw : ‖w‖ = 1) :
      |ψ z.2 * cross v w| ≤ M * D * E := by
    dsimp only [cross]
    rw [mul_left_comm, abs_mul]
    rw [mul_assoc]
    exact mul_le_mul (hfirst v hnv) (hgrad w hnw) (abs_nonneg _) (by positivity)
  have hcrossX := hblock hupper (fun j => cross (X j) (X j)) (M * D * E)
    (by dsimp [E]; positivity) (fun j => hcross (X j) (X j) (hx j) (hx j))
  have hcrossY := hblock hlower (fun i => cross (Y i) (Y i)) (M * D * E)
    (by dsimp [E]; positivity) (fun i => hcross (Y i) (Y i) (hy i) (hy i))
  have hcrossXY := hblock hlower (fun i => cross (X i.castSucc) (Y i) + cross (Y i) (X i.castSucc))
    (2 * (M * D) * E) (by dsimp [E]; positivity) (by
      intro i
      rw [mul_add]
      calc
        _ ≤ _ := (abs_add_le _ _).trans
          (add_le_add (hcross (X i.castSucc) (Y i) (hx i.castSucc) (hy i))
            (hcross (Y i) (X i.castSucc) (hy i) (hx i.castSucc)))
        _ = _ := by ring)
  -- Multiply the generator by the value bound and add all product-rule blocks.
  have hmain : |ψ z.2 * (u z * G χ z)| ≤ C₀ * (K * E) := by
    rw [mul_left_comm, abs_mul]
    exact mul_le_mul ht.2.1 hgen (abs_nonneg _) hC₀
  change |ψ z.2 * (u z * G χ z + (∑ j, cross (X j) (X j)) +
    (∑ i, cross (Y i) (Y i)) +
    ∑ i, (cross (X i.castSucc) (Y i) + cross (Y i) (X i.castSucc)))| ≤
    (C₀ * K + J) * E
  rw [mul_add, mul_add, mul_add]
  calc
    _ ≤ ((C₀ * (K * E) + N * (M * D * E)) + N * (M * D * E)) +
        N * (2 * (M * D) * E) :=
      (abs_add_le _ _).trans (add_le_add
        ((abs_add_le _ _).trans (add_le_add
          ((abs_add_le _ _).trans (add_le_add hmain hcrossX)) hcrossY)) hcrossXY)
    _ = _ := by dsimp only [J]; ring

end PathLaws.Polymer.OCY
