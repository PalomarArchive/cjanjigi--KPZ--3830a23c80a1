module

public import PathLaws.Polymer.OCY.TodaRowLinkC12ForwardIdentities
public import PathLaws.Polymer.OCY.TodaRowLiftJointRegularityExpectation
public import PathLaws.Polymer.OCY.TodaRowLiftJointRegularity
public import PathLaws.Polymer.OCY.TodaBackwardTimeExtension

@[expose] public section

/-! # Backward cutoff tests for the Toda row link -/

open MeasureTheory ProbabilityTheory
open scoped NNReal ContDiff

namespace PathLaws.Polymer.OCY

/-- The kernels chosen in `toda_row_lift_joint_semigroup_dynkin` and
`exists_finite_start_toda_row_lift_joint_dynkin` agree, since both have the
same path marginal in O'Connell, Section 8. -/
theorem toda_row_lift_forward_backward_kernel_eq (n : ℕ)
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun u w => w u) W.toMeasure) :
    Classical.choose (exists_finite_start_toda_row_lift_joint_dynkin n W hW) =
      Classical.choose (toda_row_lift_joint_semigroup_dynkin n W hW) := by
  classical
  -- Compare the two accepted endpoint laws at the terminal time.
  funext t
  ext z A hA
  have hf := (Classical.choose_spec
    (exists_finite_start_toda_row_lift_joint_dynkin n W hW)).2.2.2.1 t z ⟨t, le_rfl⟩
  have hb := (Classical.choose_spec
    (toda_row_lift_joint_semigroup_dynkin n W hW)).2.2.2.1 t z ⟨t, le_rfl⟩
  exact congrArg (fun μ : Measure _ => μ A) (hf.symm.trans hb)

/-- The mixed directional product rule of `toda_directional_second_mul`
also applies to C² functions. -/
theorem toda_directional_second_mul_c2 {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f g : E → ℝ) (hf : ContDiff ℝ 2 f)
    (hg : ContDiff ℝ 2 g) (x v w : E) :
    fderiv ℝ (fun z => fderiv ℝ (fun p => f p * g p) z v) x w =
      f x * fderiv ℝ (fun z => fderiv ℝ g z v) x w +
      g x * fderiv ℝ (fun z => fderiv ℝ f z v) x w +
      fderiv ℝ f x w * fderiv ℝ g x v +
      fderiv ℝ g x w * fderiv ℝ f x v := by
  -- Specialize the accepted three-factor rule at the constant third factor.
  have h := (toda_normalized_product_directional_fields hf hg
    (show ContDiff ℝ 2 (fun _ : E => (1 : ℝ)) from contDiff_const) x v w).2
  simp only [mul_one, fderiv_const_apply, zero_apply, mul_zero,
    add_zero] at h
  linarith only [h]

private theorem directional_mul_c2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f g : E → ℝ) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (x v : E) :
    fderiv ℝ (fun z => f z * g z) x v =
      f x * fderiv ℝ g x v + g x * fderiv ℝ f x v := by
  -- Apply the first-order product rule in the prescribed direction.
  rw [fderiv_fun_mul (hf.differentiable (by simp) x) (hg.differentiable (by simp) x)]
  rfl

private theorem sum_second_mul_c2 {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype ι] (f g : E → ℝ) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (x : E) (v w : ι → E) :
    (∑ i, fderiv ℝ (fun z => fderiv ℝ (fun p => f p * g p) z (v i)) x (w i)) =
    f x * (∑ i, fderiv ℝ (fun z => fderiv ℝ g z (v i)) x (w i)) +
    g x * (∑ i, fderiv ℝ (fun z => fderiv ℝ f z (v i)) x (w i)) +
    (∑ i, fderiv ℝ f x (w i) * fderiv ℝ g x (v i)) +
    ∑ i, fderiv ℝ g x (w i) * fderiv ℝ f x (v i) := by
  classical
  -- Expand each summand in its two specified directions.
  calc
    _ = ∑ i, (f x * fderiv ℝ (fun z => fderiv ℝ g z (v i)) x (w i) +
      g x * fderiv ℝ (fun z => fderiv ℝ f z (v i)) x (w i) +
      fderiv ℝ f x (w i) * fderiv ℝ g x (v i) +
      fderiv ℝ g x (w i) * fderiv ℝ f x (v i)) := by
        apply Finset.sum_congr rfl
        intro i _
        exact toda_directional_second_mul_c2 f g hf hg x (v i) (w i)
    _ = _ := by simp only [Finset.sum_add_distrib, Finset.mul_sum]

private theorem sum_first_mul_c2 {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype ι] (f g : E → ℝ) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (x : E) (v : ι → E) (a : ι → ℝ) :
    (∑ i, a i * fderiv ℝ (fun p => f p * g p) x (v i)) =
      f x * (∑ i, a i * fderiv ℝ g x (v i)) +
      g x * (∑ i, a i * fderiv ℝ f x (v i)) := by
  classical
  -- Expand the first derivative in each drift summand and factor the values.
  calc
    _ = ∑ i, (f x * (a i * fderiv ℝ g x (v i)) +
      g x * (a i * fderiv ℝ f x (v i))) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [directional_mul_c2 f g hf hg]
        ring
    _ = _ := by simp only [Finset.sum_add_distrib, Finset.mul_sum]

/-- The mixed generator in `exists_toda_row_link_two_moving_forward_identities`
satisfies the product rule for C² factors, with both mixed directional products. -/
theorem toda_row_link_generator_product_c2 (n : ℕ) (ψ : TodaState n → ℝ)
    (f g : TodaState (n + 1) × TodaState n → ℝ)
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (z : TodaState (n + 1) × TodaState n) :
    let U := TodaState (n + 1)
    let V := TodaState n
    let X := fun j : Fin (n + 2) => ((Pi.single j 1 : U), (0 : V))
    let Y := fun i : Fin (n + 1) => ((0 : U), (Pi.single i 1 : V))
    let b := fun (p : U × V) (i : Fin (n + 1)) => Real.exp (p.1 i.succ - p.2 i)
    let d : U × V → U := fun p => (Fin.snoc (b p) 0 : U) - Fin.cons 0 (b p)
    let γ := fun (y : V) (i : Fin (n + 1)) => fderiv ℝ ψ y (Pi.single i 1) / ψ y
    let G := fun (h : U × V → ℝ) (p : U × V) =>
      (1 / 2 : ℝ) * ((∑ j, fderiv ℝ (fun q => fderiv ℝ h q (X j)) p (X j)) +
        ∑ i, fderiv ℝ (fun q => fderiv ℝ h q (Y i)) p (Y i)) +
      (∑ i, fderiv ℝ (fun q => fderiv ℝ h q (X i.castSucc)) p (Y i)) +
      (∑ j, d p j * fderiv ℝ h p (X j)) +
      ∑ i, γ p.2 i * (fderiv ℝ h p (Y i) + fderiv ℝ h p (X i.castSucc))
    G (fun p => f p * g p) z = f z * G g z + g z * G f z +
      (∑ j, fderiv ℝ f z (X j) * fderiv ℝ g z (X j)) +
      (∑ i, fderiv ℝ f z (Y i) * fderiv ℝ g z (Y i)) +
      ∑ i, (fderiv ℝ f z (X i.castSucc) * fderiv ℝ g z (Y i) +
        fderiv ℝ f z (Y i) * fderiv ℝ g z (X i.castSucc)) := by
  classical
  intro U V X Y b d γ G
  -- Use separate sum identities for the diagonal, mixed, and drift terms.
  have hx := sum_second_mul_c2 f g hf hg z X X
  have hy := sum_second_mul_c2 f g hf hg z Y Y
  have hm := sum_second_mul_c2 f g hf hg z (fun i => X i.castSucc) Y
  have hd := sum_first_mul_c2 f g hf hg z X (d z)
  have hdy := sum_first_mul_c2 f g hf hg z Y (γ z.2)
  have hdx := sum_first_mul_c2 f g hf hg z (fun i => X i.castSucc) (γ z.2)
  dsimp only [G]
  simp only [mul_add, Finset.sum_add_distrib]
  rw [hx, hy, hm, hd, hdy, hdx]
  -- The two equal diagonal cross sums cancel the factor one half.
  simp only [mul_comm (fderiv ℝ g z _)]
  ring

/-- The backward transition test for the kernel used by
`exists_toda_row_link_two_c12_moving_forward_identities` has continuous value,
spatial jets and generator field, and its time derivative holds on the closed strip;
see `toda_row_lift_backward_within_derivative` and
`toda_row_lift_transition_spatial_derivatives_joint_continuous`. -/
theorem toda_row_lift_backward_test_regularity (n : ℕ)
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun u w => w u) W.toMeasure)
    (f : TodaState (n + 1) × TodaState n → ℝ)
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) (T : ℝ≥0) :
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
    let u := fun (s : ℝ) (z : U × V) => ∫ y, f y ∂P ((T : ℝ) - s).toNNReal z
    Continuous (fun p : ℝ × (U × V) => u p.1 p.2) ∧
    Continuous (fun p : ℝ × (U × V) => fderiv ℝ (u p.1) p.2) ∧
    Continuous (fun p : ℝ × (U × V) => fderiv ℝ (fderiv ℝ (u p.1)) p.2) ∧
    Continuous (fun p : ℝ × (U × V) => G (u p.1) p.2) ∧
    (∀ s, ContDiff ℝ 2 (u s)) ∧
    (∀ z, u T z = f z) ∧
    (∀ s ∈ Set.Icc (0 : ℝ) (T : ℝ), ∀ z,
      Integrable f (P ((T : ℝ) - s).toNNReal z) ∧
      Integrable (G f) (P ((T : ℝ) - s).toNNReal z) ∧
      HasDerivWithinAt (fun r => u r z) (-G (u s) z) (Set.Icc 0 (T : ℝ)) s) ∧
    ∀ s z, Integrable f (P ((T : ℝ) - s).toNNReal z) := by
  classical
  intro ψ P U V X Y b d γ G u
  -- Identify the independently chosen kernels using their common path law.
  have hk := toda_row_lift_forward_backward_kernel_eq n W hW
  have hv := toda_row_lift_transition_value_joint_continuous n W hW f hf hfc
  have hd := toda_row_lift_transition_spatial_derivatives_joint_continuous n W hW f
    (hf.of_le (by simp)) hfc
  have hg := toda_row_lift_generator_expectation_joint_continuous n W hW f hf hfc
  have he := toda_row_lift_backward_within_derivative n W hW f hf hfc T
  have hc := toda_row_lift_generator_semigroup n W hW f hf hfc
  rw [← hk] at hv hd hg he hc
  -- Compose the joint fields with remaining time and the unchanged spatial point.
  have hmap : Continuous (fun p : ℝ × (U × V) =>
      (((T : ℝ) - p.1).toNNReal, p.2)) :=
    (continuous_real_toNNReal.comp (continuous_const.sub continuous_fst)).prodMk continuous_snd
  refine ⟨hv.2.1.comp hmap, hd.2.1.comp hmap, hd.2.2.comp hmap, ?_,
    fun s => hv.2.2 _, ?_, he, fun s z => hv.1 _ z⟩
  · -- Generator commutation identifies its continuous expectation with the literal field.
    have hgen : (fun p : ℝ × (U × V) => G (u p.1) p.2) =
        (fun p => ∫ y, G f y ∂P ((T : ℝ) - p.1).toNNReal p.2) := by
      funext p
      exact (hc _ p.2).2.2
    rw [hgen]
    exact hg.2.comp hmap
  · -- The forward kernel starts from the identity, so the terminal test is f.
    intro z
    have hzero := (Classical.choose_spec
      (exists_finite_start_toda_row_lift_joint_dynkin n W hW)).2.1
    change P 0 = Kernel.id at hzero
    dsimp only [u]
    rw [sub_self, Real.toNNReal_zero, hzero, Kernel.id_apply, integral_dirac]

/-- The cutoff value and time field for the backward transition in
`toda_row_lift_backward_test_regularity` are continuous, share a compact spatial
support, and have the required within-strip derivative and terminal value. -/
theorem toda_row_lift_backward_cutoff_time (n : ℕ)
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun u w => w u) W.toMeasure)
    (f χ : TodaState (n + 1) × TodaState n → ℝ)
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) (T : ℝ≥0) :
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
    let u := fun (s : ℝ) (z : U × V) => ∫ y, f y ∂P ((T : ℝ) - s).toNNReal z
    let H := fun p : ℝ × (U × V) => χ p.2 * u p.1 p.2
    let a := fun p : ℝ × (U × V) => -χ p.2 * G (u p.1) p.2
    Continuous H ∧ Continuous a ∧
    (∃ B : Set (U × V), IsCompact B ∧ ∀ s z, z ∉ B → H (s,z) = 0 ∧ a (s,z) = 0) ∧
    (∀ s ∈ Set.Icc (0 : ℝ) (T : ℝ), ∀ z,
      HasDerivWithinAt (fun r => H (r,z)) (a (s,z)) (Set.Icc 0 (T : ℝ)) s) ∧
    (∀ z, H (T,z) = χ z * f z) ∧
    ∀ s z, Integrable f (P ((T : ℝ) - s).toNNReal z) := by
  classical
  intro ψ P U V X Y b d γ G u H a
  have hr := toda_row_lift_backward_test_regularity n W hW f hf hfc T
  -- Multiply the jointly continuous value and generator fields by the cutoff.
  refine ⟨(hχ.continuous.comp continuous_snd).mul hr.1,
    (hχ.continuous.comp continuous_snd).neg.mul hr.2.2.2.1, ?_, ?_, ?_, hr.2.2.2.2.2.2.2⟩
  · -- Both fields vanish outside the compact support of the cutoff.
    refine ⟨tsupport χ, hχc, ?_⟩
    intro s z hz
    have hz0 : χ z = 0 := image_eq_zero_of_notMem_tsupport hz
    simp only [H, a, hz0, zero_mul, neg_zero, and_self]
  · -- The spatial cutoff is constant in time, so the within derivative multiplies.
    intro s hs z
    have ht := (hr.2.2.2.2.2.2.1 s hs z).2.2
    have hm := ht.const_mul (χ z)
    simpa only [H, a, mul_neg, neg_mul] using hm
  · -- At the terminal time the backward transition is the identity.
    intro z
    dsimp only [H]
    have hu : u T z = f z := hr.2.2.2.2.2.1 z
    rw [hu]

private theorem c2_directional_hessian {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : E → ℝ) (hg : ContDiff ℝ 2 g) (z v w : E) :
    fderiv ℝ (fun x => fderiv ℝ g x v) z w = fderiv ℝ (fderiv ℝ g) z w v := by
  -- Evaluation in a fixed direction commutes with the derivative of the differential.
  rw [fderiv_clm_apply ((hg.fderiv_right (m := 1) (by norm_num)).differentiable
    (by norm_num) z) (differentiableAt_const v)]
  simp only [add_apply, ContinuousLinearMap.comp_apply, fderiv_const_apply,
    zero_apply, map_zero, zero_add, ContinuousLinearMap.flip_apply]

private theorem cutoff_spatial_fields {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} (v : ι → E) (χ : E → ℝ) (hχ : ContDiff ℝ 2 χ)
    (u : ℝ → E → ℝ)
    (hu : Continuous (fun p : ℝ × E => u p.1 p.2))
    (hu₁ : Continuous (fun p : ℝ × E => fderiv ℝ (u p.1) p.2))
    (hu₂ : Continuous (fun p : ℝ × E => fderiv ℝ (fderiv ℝ (u p.1)) p.2))
    (huC : ∀ t, ContDiff ℝ 2 (u t)) :
    let H := fun p : ℝ × E => χ p.2 * u p.1 p.2
    let D := fun (i : ι) (p : ℝ × E) => fderiv ℝ (fun z => H (p.1,z)) p.2 (v i)
    let DD := fun (i j : ι) (p : ℝ × E) =>
      fderiv ℝ (fun z => D i (p.1,z)) p.2 (v j)
    (∀ i, Continuous (D i)) ∧ (∀ i j, Continuous (DD i j)) ∧
    (∀ t z, z ∉ tsupport χ → (∀ i, D i (t,z) = 0) ∧
      (∀ i j, DD i j (t,z) = 0)) ∧
    (∀ i t z q, HasDerivAt (fun s : ℝ => H (t, z + s • v i))
      (D i (t, z + q • v i)) q) ∧
    ∀ i j t z q, HasDerivAt (fun s : ℝ => D i (t, z + s • v j))
      (DD i j (t, z + q • v j)) q := by
  classical
  intro H D DD
  -- The first and second differentials of the cutoff are jointly continuous.
  have hc : Continuous (fun p : ℝ × E => χ p.2) := hχ.continuous.comp continuous_snd
  have hc₁ : Continuous (fun p : ℝ × E => fderiv ℝ χ p.2) :=
    (hχ.continuous_fderiv (by norm_num)).comp continuous_snd
  have hc₂ : Continuous (fun p : ℝ × E => fderiv ℝ (fderiv ℝ χ) p.2) :=
    ((hχ.fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by norm_num)).comp
      continuous_snd
  have hs (t : ℝ) : ContDiff ℝ 2 (fun z => H (t,z)) := hχ.mul (huC t)
  -- The product and Hessian rules express each jet through continuous fields.
  have hD (i : ι) : D i = fun p => χ p.2 * fderiv ℝ (u p.1) p.2 (v i) +
      u p.1 p.2 * fderiv ℝ χ p.2 (v i) := by
    funext p
    exact directional_mul_c2 χ (u p.1) hχ (huC p.1) p.2 (v i)
  have hDD (i j : ι) : DD i j = fun p =>
      χ p.2 * fderiv ℝ (fderiv ℝ (u p.1)) p.2 (v j) (v i) +
      u p.1 p.2 * fderiv ℝ (fderiv ℝ χ) p.2 (v j) (v i) +
      fderiv ℝ χ p.2 (v j) * fderiv ℝ (u p.1) p.2 (v i) +
      fderiv ℝ (u p.1) p.2 (v j) * fderiv ℝ χ p.2 (v i) := by
    funext p
    dsimp only [DD, D, H]
    rw [toda_directional_second_mul_c2 χ (u p.1) hχ (huC p.1),
      c2_directional_hessian (u p.1) (huC p.1), c2_directional_hessian χ hχ]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i
    rw [hD]
    exact (hc.mul (hu₁.clm_apply continuous_const)).add
      (hu.mul (hc₁.clm_apply continuous_const))
  · intro i j
    rw [hDD]
    exact (((hc.mul ((hu₂.clm_apply continuous_const).clm_apply continuous_const)).add
      (hu.mul ((hc₂.clm_apply continuous_const).clm_apply continuous_const))).add
      ((hc₁.clm_apply continuous_const).mul (hu₁.clm_apply continuous_const))).add
      ((hu₁.clm_apply continuous_const).mul (hc₁.clm_apply continuous_const))
  · -- The support of every derivative is contained in the cutoff support.
    intro t z hz
    have hzχ : χ z = 0 := image_eq_zero_of_notMem_tsupport hz
    have hzχ₁ : fderiv ℝ χ z = 0 := fderiv_of_notMem_tsupport ℝ hz
    have hzχ₂ (i : ι) : fderiv ℝ (fun x => fderiv ℝ χ x (v i)) z = 0 :=
      fderiv_of_notMem_tsupport ℝ (fun h => hz ((tsupport_fderiv_apply_subset ℝ (v i)) h))
    have hzχ₂' (i j : ι) : fderiv ℝ (fderiv ℝ χ) z (v j) (v i) = 0 := by
      rw [← c2_directional_hessian χ hχ z (v i) (v j), hzχ₂ i]
      rfl
    constructor
    · intro i
      rw [hD]
      simp only [hzχ, hzχ₁, zero_apply, zero_mul, mul_zero, add_zero]
    · intro i j
      rw [hDD]
      simp only [hzχ, hzχ₁, hzχ₂' i j, zero_apply, zero_mul, mul_zero, add_zero]
  · -- Chain the spatial differential along each affine coordinate line.
    intro i t z q
    simpa only [D, one_smul, Function.comp_def, id_eq] using
      ((hs t).differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt q
        (((hasDerivAt_id q).smul_const (v i)).const_add z)
  · -- The C² slice has a C¹ directional derivative, giving the second line identity.
    intro i j t z q
    have hi : ContDiff ℝ 1 (fun x => D i (t,x)) :=
      ((hs t).fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
    simpa only [DD, one_smul, Function.comp_def, id_eq] using
      (hi.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt q
        (((hasDerivAt_id q).smul_const (v j)).const_add z)

/-- The actual cutoff test from `toda_row_lift_backward_cutoff_time` admits
global C¹,² fields by `exists_closed_strip_c12_extension`. -/
theorem exists_toda_row_lift_backward_cutoff_extension (n : ℕ)
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun u w => w u) W.toMeasure)
    (f χ : TodaState (n + 1) × TodaState n → ℝ)
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (T : ℝ≥0) (hT : 0 < (T : ℝ)) :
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
    let u := fun (s : ℝ) (z : U × V) => ∫ y, f y ∂P ((T : ℝ) - s).toNNReal z
    let H := fun p : ℝ × (U × V) => χ p.2 * u p.1 p.2
    let a := fun p : ℝ × (U × V) => -χ p.2 * G (u p.1) p.2
    let v := Sum.elim X Y
    let D := fun (i : Fin (n + 2) ⊕ Fin (n + 1)) (p : ℝ × (U × V)) =>
      fderiv ℝ (fun z => H (p.1,z)) p.2 (v i)
    let DD := fun (i j : Fin (n + 2) ⊕ Fin (n + 1)) (p : ℝ × (U × V)) =>
      fderiv ℝ (fun z => D i (p.1,z)) p.2 (v j)
    (∀ s z, Integrable f (P ((T : ℝ) - s).toNNReal z)) ∧
    ∃ (F A : ℝ × (U × V) → ℝ)
      (D₁ : (Fin (n + 2) ⊕ Fin (n + 1)) → ℝ × (U × V) → ℝ)
      (D₂ : (Fin (n + 2) ⊕ Fin (n + 1)) → (Fin (n + 2) ⊕ Fin (n + 1)) →
        ℝ × (U × V) → ℝ),
      Continuous F ∧ HasCompactSupport F ∧ Continuous A ∧
      (∀ i, Continuous (D₁ i)) ∧ (∀ i j, Continuous (D₂ i j)) ∧
      (∀ t z, HasDerivAt (fun s => F (s,z)) (A (t,z)) t) ∧
      (∀ i t z q, HasDerivAt (fun s : ℝ => F (t,z + s • v i))
        (D₁ i (t,z + q • v i)) q) ∧
      (∀ i j t z q, HasDerivAt (fun s : ℝ => D₁ i (t,z + s • v j))
        (D₂ i j (t,z + q • v j)) q) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) (T : ℝ), ∀ z, F (t,z) = H (t,z) ∧
        A (t,z) = a (t,z) ∧ (∀ i, D₁ i (t,z) = D i (t,z)) ∧
        ∀ i j, D₂ i j (t,z) = DD i j (t,z)) := by
  classical
  intro ψ P U V X Y b d γ G u H a v D DD
  have hr := toda_row_lift_backward_test_regularity n W hW f hf hfc T
  have ht := toda_row_lift_backward_cutoff_time n W hW f χ hf hfc hχ hχc T
  -- The cutoff product has continuous spatial jets and affine-line derivatives.
  have hj := cutoff_spatial_fields v χ (hχ.of_le (by simp)) u
    hr.1 hr.2.1 hr.2.2.1 hr.2.2.2.2.1
  -- All strip fields vanish outside the single compact cutoff support.
  have hz : ∀ t ∈ Set.Icc (0 : ℝ) (T : ℝ), ∀ z, z ∉ tsupport χ →
      H (t,z) = 0 ∧ a (t,z) = 0 ∧ (∀ i, D i (t,z) = 0) ∧
      (∀ i j, DD i j (t,z) = 0) := by
    intro t _ z hz
    have hχz : χ z = 0 := image_eq_zero_of_notMem_tsupport hz
    refine ⟨?_, ?_, (hj.2.2.1 t z hz).1, (hj.2.2.1 t z hz).2⟩
    · simp only [H, hχz, zero_mul]
    · simp only [a, hχz, neg_zero, zero_mul]
  -- Reflect and cut off the strip fields using the accepted C¹,² extension.
  refine ⟨hr.2.2.2.2.2.2.2, ?_⟩
  exact exists_closed_strip_c12_extension v hT H a D DD (tsupport χ) hχc
    ht.1.continuousOn ht.2.1.continuousOn
    (fun i => (hj.1 i).continuousOn) (fun i j => (hj.2.1 i j).continuousOn)
    hz ht.2.2.2.1 (fun i t _ z q => hj.2.2.2.1 i t z q)
    (fun i j t _ z q => hj.2.2.2.2 i j t z q)

/-- The C² cutoff residual has exactly the diagonal and mixed terms of the
literal generator in `exists_toda_row_link_two_c12_moving_forward_identities`. -/
theorem toda_row_link_cutoff_residual_c2 (n : ℕ) (ψ : TodaState n → ℝ)
    (f g : TodaState (n + 1) × TodaState n → ℝ)
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (z : TodaState (n + 1) × TodaState n) :
    let U := TodaState (n + 1)
    let V := TodaState n
    let X := fun j : Fin (n + 2) => ((Pi.single j 1 : U), (0 : V))
    let Y := fun i : Fin (n + 1) => ((0 : U), (Pi.single i 1 : V))
    let b := fun (p : U × V) (i : Fin (n + 1)) => Real.exp (p.1 i.succ - p.2 i)
    let d : U × V → U := fun p => (Fin.snoc (b p) 0 : U) - Fin.cons 0 (b p)
    let γ := fun (y : V) (i : Fin (n + 1)) => fderiv ℝ ψ y (Pi.single i 1) / ψ y
    let G := fun (h : U × V → ℝ) (p : U × V) =>
      (1 / 2 : ℝ) * ((∑ j, fderiv ℝ (fun q => fderiv ℝ h q (X j)) p (X j)) +
        ∑ i, fderiv ℝ (fun q => fderiv ℝ h q (Y i)) p (Y i)) +
      (∑ i, fderiv ℝ (fun q => fderiv ℝ h q (X i.castSucc)) p (Y i)) +
      (∑ j, d p j * fderiv ℝ h p (X j)) +
      ∑ i, γ p.2 i * (fderiv ℝ h p (Y i) + fderiv ℝ h p (X i.castSucc))
    (-f z * G g z) + G (fun p => f p * g p) z = g z * G f z +
      (∑ j, fderiv ℝ f z (X j) * fderiv ℝ g z (X j)) +
      (∑ i, fderiv ℝ f z (Y i) * fderiv ℝ g z (Y i)) +
      ∑ i, (fderiv ℝ f z (X i.castSucc) * fderiv ℝ g z (Y i) +
        fderiv ℝ f z (Y i) * fderiv ℝ g z (X i.castSucc)) := by
  -- Apply the C² generator product rule and cancel the backward time term.
  intro U V X Y b d γ G
  have hp := toda_row_link_generator_product_c2 n ψ f g hf hg z
  change G (fun p => f p * g p) z = f z * G g z + g z * G f z +
    (∑ j, fderiv ℝ f z (X j) * fderiv ℝ g z (X j)) +
    (∑ i, fderiv ℝ f z (Y i) * fderiv ℝ g z (Y i)) +
    ∑ i, (fderiv ℝ f z (X i.castSucc) * fderiv ℝ g z (Y i) +
      fderiv ℝ f z (Y i) * fderiv ℝ g z (X i.castSucc)) at hp
  rw [hp]
  ring

/-- The difference of terminal expectations on the actual two curves equals the
difference of their time-integrated cutoff commutators. This auxiliary identity
is used at O'Connell, Proposition 8.1, via
`exists_toda_row_link_two_c12_moving_forward_identities`. -/
theorem exists_toda_row_link_backward_cutoff_identity (n : ℕ)
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun u w => w u) W.toMeasure) :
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
    ∃ ψU : U → ℝ, ContDiff ℝ ∞ ψU ∧ (∀ x, whittaker_value (n + 1) x (ψU x)) ∧
      ∃ K : ℝ≥0 → Kernel U U, is_conservative_transition_semigroup (n + 1) K ∧
        (∀ (t : ℝ≥0) (x : U),
        (∀ w : InputPaths (n + 1), IntervalIntegrable (fun s : ℝ =>
          ∑ i : Fin (n + 1), Real.exp ((x i.succ + w i.succ s.toNNReal) -
            (x i.castSucc + w i.castSucc s.toNNReal))) volume 0 (t : ℝ)) ∧
        K t x =
      Measure.map (fun w : InputPaths (n + 1) => fun i => x i + w i t)
        ((brownianInputLaw (n + 1) W).withDensity (fun w => ENNReal.ofReal
          (Real.exp (-(∫ s : ℝ in 0..(t : ℝ), ∑ i : Fin (n + 1),
            Real.exp ((x i.succ + w i.succ s.toNNReal) -
              (x i.castSucc + w i.castSucc s.toNNReal)))) *
            ψU (fun i => x i + w i t) / ψU x)))) ∧
      ∃ Λ : Kernel U (U × V), IsMarkovKernel Λ ∧
      (∀ x, Λ x = ((volume : Measure V).withDensity (fun y => ENNReal.ofReal
        (Real.exp (-∑ i : Fin (n + 1),
          (Real.exp (y i - x i.castSucc) + Real.exp (x i.succ - y i))) * ψ y / ψU x))).map
            (fun y => (x, y))) ∧
      ∀ (f χ : U × V → ℝ), ContDiff ℝ ∞ f → HasCompactSupport f →
        ContDiff ℝ ∞ χ → HasCompactSupport χ → (∀ z ∈ tsupport f, χ z = 1) →
        ∀ (T : ℝ≥0), 0 < (T : ℝ) → ∀ x : U,
          let u := fun (s : ℝ) (z : U × V) => ∫ y, f y ∂P ((T : ℝ) - s).toNNReal z
          let C := fun s z => u s z * G χ z +
            (∑ j, fderiv ℝ χ z (X j) * fderiv ℝ (u s) z (X j)) +
            (∑ i, fderiv ℝ χ z (Y i) * fderiv ℝ (u s) z (Y i)) +
            ∑ i, (fderiv ℝ χ z (X i.castSucc) * fderiv ℝ (u s) z (Y i) +
              fderiv ℝ χ z (Y i) * fderiv ℝ (u s) z (X i.castSucc))
          let μ := fun t => (Kernel.comp (P t) Λ) x
          let ν := fun t => (Kernel.comp Λ (K t)) x
          let Q := fun (ρ : ℝ≥0 → Measure (U × V)) =>
            Integrable f (ρ T) ∧
            (∀ t ∈ Set.Icc (0 : ℝ) T, Integrable (C t) (ρ t.toNNReal)) ∧
            IntervalIntegrable (fun t : ℝ => ∫ z, C t z ∂ρ t.toNNReal) volume 0 T
          (∀ s z, Integrable f (P ((T : ℝ) - s).toNNReal z)) ∧ Q μ ∧ Q ν ∧
          (∫ z, f z ∂μ T) - (∫ z, f z ∂ν T) =
            (∫ t : ℝ in 0..T, ∫ z, C t z ∂μ t.toNNReal) -
            (∫ t : ℝ in 0..T, ∫ z, C t z ∂ν t.toNNReal) := by
  classical
  intro ψ P U V X Y b d γ G
  obtain ⟨ψU, hs, hψU, _, _, K, hsem, hK, Λ, hΛ, hfiber, _, _, _, _, _, _,
    hzero, _, _, _, hforward⟩ := exists_toda_row_link_two_c12_moving_forward_identities n W hW
  -- The unit-weight potential is integrable on every path and horizon.
  have hK' (t : ℝ≥0) (x : U) := hK t x
  have hpot (t : ℝ≥0) (x : U) (w : InputPaths (n + 1)) :
      IntervalIntegrable (fun s : ℝ => ∑ i : Fin (n + 1),
        Real.exp ((x i.succ + w i.succ s.toNNReal) -
          (x i.castSucc + w i.castSucc s.toNNReal))) volume 0 t := by
    simpa only [mul_one] using
      (row_lift_moving_weighted_potential_continuous (n + 1) w (fun _ => 1)).1 t x
  refine ⟨ψU, hs, hψU, K, hsem, fun t x => ⟨hpot t x, hK' t x⟩, Λ, hΛ, hfiber, ?_⟩
  intro f χ hf hfc hχ hχc hone T hT x u C μ ν Q
  -- Apply the two forward identities to the actual closed-strip extension.
  obtain ⟨_, F, A, D, DD, hF, hFc, hA, hD, hDD, ht, hd, hdd, heq⟩ :=
    exists_toda_row_lift_backward_cutoff_extension n W hW f χ hf hfc hχ hχc T hT
  have hr := toda_row_lift_backward_test_regularity n W hW f hf hfc T
  obtain ⟨hμ, hν⟩ := hforward F A D DD hF hFc hA hD hDD ht hd hdd T x
  let R := fun t (z : U × V) => A (t,z) +
    ((1 / 2 : ℝ) * ((∑ j, DD (.inl j) (.inl j) (t,z)) +
      ∑ i, DD (.inr i) (.inr i) (t,z)) +
    (∑ i, DD (.inl i.castSucc) (.inr i) (t,z)) +
    (∑ j, d z j * D (.inl j) (t,z)) +
    ∑ i, γ z.2 i * (D (.inr i) (t,z) + D (.inl i.castSucc) (t,z)))
  -- Substitute the strip jets and cancel the backward generator term.
  have hR (t : ℝ) (hst : t ∈ Set.Icc (0 : ℝ) T) : R t = C t := by
    funext z
    let H : U × V → ℝ := fun p => χ p * u t p
    let v := Sum.elim X Y
    have ha : A (t,z) = -χ z * G (u t) z := (heq t hst z).2.1
    have h₁ i : D i (t,z) = fderiv ℝ H z (v i) := (heq t hst z).2.2.1 i
    have h₂ i j : DD i j (t,z) =
        fderiv ℝ (fun p => fderiv ℝ H p (v i)) z (v j) := (heq t hst z).2.2.2 i j
    simp only [R, ha, h₁, h₂, v, Sum.elim_inl, Sum.elim_inr]
    exact toda_row_link_cutoff_residual_c2 n ψ χ (u t)
      (hχ.of_le (by simp)) (hr.2.2.2.2.1 t) z
  -- At terminal time the backward test is f, which the cutoff leaves unchanged.
  have hterminal : (fun z => F (T,z)) = f := by
    funext z
    have hv : u T z = f z := hr.2.2.2.2.2.1 z
    calc
      F (T,z) = χ z * u T z := (heq T ⟨T.coe_nonneg, le_rfl⟩ z).1
      _ = f z := by
        rw [hv]
        by_cases hz : z ∈ tsupport f
        · rw [hone z hz, one_mul]
        · rw [image_eq_zero_of_notMem_tsupport hz, mul_zero]
  -- Transfer the spatial and time integrability and the identity on each curve.
  have transfer (ρ : ℝ≥0 → Measure (U × V))
      (hFρ : Integrable (fun z => F (T,z)) (ρ T))
      (hFρ0 : Integrable (fun z => F (0,z)) (ρ 0))
      (hsp : ∀ t ∈ Set.Icc (0 : ℝ) T, Integrable (R t) (ρ t.toNNReal))
      (hti : IntervalIntegrable (fun t : ℝ => ∫ z, R t z ∂ρ t.toNNReal) volume 0 T)
      (hid : (∫ z, F (T,z) ∂ρ T) - (∫ z, F (0,z) ∂ρ 0) =
        ∫ t : ℝ in 0..T, ∫ z, R t z ∂ρ t.toNNReal) :
      Integrable (fun z => F (0,z)) (ρ 0) ∧ Q ρ ∧ (∫ z, f z ∂ρ T) - (∫ z, F (0,z) ∂ρ 0) =
        ∫ t : ℝ in 0..T, ∫ z, C t z ∂ρ t.toNNReal := by
    have hi : Set.EqOn (fun t : ℝ => ∫ z, R t z ∂ρ t.toNNReal)
        (fun t : ℝ => ∫ z, C t z ∂ρ t.toNNReal) (Set.uIcc 0 (T : ℝ)) := by
      rw [Set.uIcc_of_le T.coe_nonneg]
      intro t hs
      simp only [hR t hs]
    refine ⟨hFρ0, ⟨hterminal ▸ hFρ, fun t hs => hR t hs ▸ hsp t hs, ?_⟩, ?_⟩
    · apply hti.congr_ae
      exact ae_restrict_of_forall_mem measurableSet_uIoc (hi.mono Set.uIoc_subset_uIcc)
    · rw [← hterminal, hid, intervalIntegral.integral_congr hi]
  obtain ⟨_, hqμ, hiμ⟩ := transfer μ hμ.1 hμ.2.1 hμ.2.2.1 hμ.2.2.2.1 hμ.2.2.2.2
  obtain ⟨_, hqν, hiν⟩ := transfer ν hν.1 hν.2.1 hν.2.2.1 hν.2.2.2.1 hν.2.2.2.2
  -- The initial expectations agree because both curves start from the same link.
  have hinit : μ 0 = ν 0 := (hzero x).1.trans (hzero x).2.symm
  rw [hinit] at hiμ
  exact ⟨hr.2.2.2.2.2.2.2, hqμ, hqν, by linarith only [hiμ, hiν]⟩

end PathLaws.Polymer.OCY

end
