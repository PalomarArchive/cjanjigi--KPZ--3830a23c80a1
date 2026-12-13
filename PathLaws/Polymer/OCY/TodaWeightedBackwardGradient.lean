module

public import PathLaws.Polymer.OCY.TodaRowLiftBackward
public import PathLaws.Polymer.OCY.TodaKilledHarmonic

@[expose] public section

/-! # Bounds for the finite-start Toda backward test -/

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ContDiff Topology

namespace PathLaws.Polymer.OCY
open RowLiftAux

/-- The Markov kernel in `toda_row_lift_backward_equation` preserves a
uniform bound for a compact continuous terminal test, including at time zero. -/
theorem toda_row_lift_backward_test_uniform_bound (n : ℕ)
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun u w => w u) W.toMeasure)
    (f : TodaState (n + 1) × TodaState n → ℝ)
    (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f) :
    let P := Classical.choose (toda_row_lift_joint_semigroup_dynkin n W hW)
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : ℝ≥0) z,
      Integrable f (P t z) ∧ |∫ y, f y ∂P t z| ≤ C := by
  classical
  intro P
  -- Compactness bounds the terminal test independently of time and state.
  obtain ⟨c, hc⟩ := hfc.exists_bound_of_continuous hf.continuous
  refine ⟨max 0 c, le_max_left _ _, ?_⟩
  intro t z
  have hm := (Classical.choose_spec (toda_row_lift_joint_semigroup_dynkin n W hW)).1
  let : IsMarkovKernel (P t) := hm t
  -- The actual transition is a probability measure and preserves that bound.
  refine ⟨?_, ?_⟩
  · simpa only [zero_add] using
      (toda_row_lift_spatial_semigroup n W hW f hf hfc t).2.2 0 z |>.1
  · have hb := norm_integral_le_of_norm_le_const (μ := P t z)
      (Filter.Eventually.of_forall hc)
    simp only [probReal_univ, mul_one] at hb
    simpa only [Real.norm_eq_abs] using
      hb.trans (le_max_right 0 c)

/-- The value part of the weighted backward test grows at most exponentially,
by `whittaker_values_exp_growth` and `toda_row_lift_backward_test_uniform_bound`. -/
theorem toda_row_lift_weighted_backward_value_bound (n : ℕ)
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun u w => w u) W.toMeasure)
    (f : TodaState (n + 1) × TodaState n → ℝ)
    (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f) :
    let ψ := Classical.choose (exists_finite_start_toda_row_lift_stopped_mesh n)
    let P := Classical.choose (toda_row_lift_joint_semigroup_dynkin n W hW)
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (t : ℝ≥0) z,
      Integrable f (P t z) ∧
      ψ z.2 * |∫ y, f y ∂P t z| ≤ B * Real.exp ‖z.2‖ := by
  classical
  intro ψ P
  -- The compact test and all of its Markov evolutions share one bound.
  obtain ⟨C, hC, hbound⟩ := toda_row_lift_backward_test_uniform_bound n W hW f hf hfc
  -- The accepted Whittaker value has a rank-dependent exponential bound.
  obtain ⟨D, hD, hgrowth⟩ := whittaker_values_exp_growth n
  have hv := (Classical.choose_spec (exists_finite_start_toda_row_lift_stopped_mesh n)).2.1
  refine ⟨D * C, mul_nonneg hD hC, fun t z => ⟨(hbound t z).1, ?_⟩⟩
  have hp : 0 ≤ ψ z.2 := (hv z.2).2.1.le
  have hg : ψ z.2 ≤ D * Real.exp ‖z.2‖ := by
    simpa only [abs_of_nonneg hp] using (hgrowth ψ hv z.2).1
  calc
    ψ z.2 * |∫ y, f y ∂P t z| ≤ (D * Real.exp ‖z.2‖) * C :=
      mul_le_mul hg (hbound t z).2 (abs_nonneg _) (mul_nonneg hD (Real.exp_nonneg _))
    _ = (D * C) * Real.exp ‖z.2‖ := by ring


/-- The unnormalized terminal numerator in `toda_row_lift_backward_equation`
has a time-, state-, and driver-uniform first derivative bound, by
`toda_killing_derivative_bound` and `chosen_toda_joint_endpoint_operator_bounds`. -/
theorem toda_row_lift_numerator_derivative_bound (n : ℕ)
    (ψ : TodaState n → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (f : TodaState (n + 1) × TodaState n → ℝ)
    (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (t : ℝ≥0)
      (p : C(Set.Iic t, EuclideanSpace ℝ (Fin (n + 1))))
      (w : C(Set.Iic t, ℝ)) (v : InputPaths n)
      (z : TodaState (n + 1) × TodaState n),
      let H := fun z : TodaState (n + 1) × TodaState n =>
        (Classical.choose (exists_toda_row_lift_path n) t z.1
          (p + ContinuousMap.const (Set.Iic t) (WithLp.toLp 2 z.2)) w ⟨t, le_rfl⟩,
          fun i => z.2 i + p ⟨t, le_rfl⟩ i)
      let J := fun z : TodaState (n + 1) × TodaState n =>
        Real.exp (-(∫ r : ℝ in 0..(t : ℝ), ∑ i : Fin n,
          Real.exp ((z.2 i.succ + v i.succ r.toNNReal) -
            (z.2 i.castSucc + v i.castSucc r.toNNReal))))
      IntervalIntegrable (fun r : ℝ => ∑ i : Fin n,
        Real.exp ((z.2 i.succ + v i.succ r.toNNReal) -
          (z.2 i.castSucc + v i.castSucc r.toNNReal))) volume 0 (t : ℝ) ∧
      ‖fderiv ℝ (fun z => J z * (ψ (H z).2 * f (H z))) z‖ ≤ B := by
  classical
  let E := TodaState (n + 1) × TodaState n
  let G := fun z : E => ψ z.2 * f z
  obtain ⟨hG, _, c, hc, hcb⟩ := toda_whittaker_terminal_test_bounds n ψ hψ f hf hfc
  let D : ℝ := 1 + 4 * (((n + 1 : ℕ) : ℝ))
  have hD : 0 ≤ D := by dsimp [D]; positivity
  refine ⟨2 * c + c * D, by positivity, ?_⟩
  intro t p w v z H J
  let k := fun y : TodaState n => Real.exp (-(∫ r : ℝ in 0..(t : ℝ),
    ∑ i : Fin n, Real.exp ((y i.succ + v i.succ r.toNNReal) -
      (y i.castSucc + v i.castSucc r.toNNReal))))
  have hk : ContDiff ℝ 2 k := (contDiff_toda_killing_factor n t v 2).2
  have hJ : DifferentiableAt ℝ J z := (hk.differentiable (by norm_num) _).comp z differentiableAt_snd
  have hH : DifferentiableAt ℝ H z :=
    (contDiff_chosen_toda_joint_endpoint n t 2 p w).differentiable (by norm_num) z
  have hGH : DifferentiableAt ℝ (G ∘ H) z := (hG.differentiable (by norm_num) _).comp z hH
  -- Pull the killing derivative back along the norm-one lower projection.
  have hJb : ‖fderiv ℝ J z‖ ≤ 2 := by
    change ‖fderiv ℝ (k ∘ Prod.snd) z‖ ≤ 2
    rw [fderiv_comp z (hk.differentiable (by norm_num) _) differentiableAt_snd, fderiv_snd]
    calc
      _ ≤ ‖fderiv ℝ k z.2‖ * ‖ContinuousLinearMap.snd ℝ (TodaState (n + 1)) (TodaState n)‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 2 * 1 := mul_le_mul (toda_killing_derivative_bound n t v z.2).2
        (ContinuousLinearMap.norm_snd_le ℝ _ _) (norm_nonneg _) (by norm_num)
      _ = 2 := by ring
  -- The terminal product derivative is controlled by the endpoint operator bound.
  have hGHb : ‖fderiv ℝ (G ∘ H) z‖ ≤ c * D := by
    rw [fderiv_comp z (hG.differentiable (by norm_num) _) hH]
    calc
      _ ≤ ‖fderiv ℝ G (H z)‖ * ‖fderiv ℝ H z‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ c * D := mul_le_mul (hcb (H z)).2.1
        (chosen_toda_joint_endpoint_operator_bounds n t p w z).1 (norm_nonneg _) hc
  -- The killing integral is defined and its exponential is at most one.
  obtain ⟨hJint, hJpos, hJle⟩ := row_lift_killing_factor_le_one n t z.2 v
  have hJval : ‖J z‖ ≤ 1 := by
    simpa only [J, Real.norm_eq_abs, abs_of_pos hJpos] using hJle
  refine ⟨hJint, ?_⟩
  -- The product rule gives the claimed uniform numerator bound.
  change ‖fderiv ℝ (J * (G ∘ H)) z‖ ≤ _
  rw [fderiv_mul hJ hGH]
  calc
    _ ≤ ‖J z • fderiv ℝ (G ∘ H) z‖ + ‖(G ∘ H) z • fderiv ℝ J z‖ := norm_add_le _ _
    _ ≤ 1 * (c * D) + c * 2 := by
      simp only [norm_smul, Real.norm_eq_abs]
      gcongr
      · simpa only [Real.norm_eq_abs] using hJval
      · simpa only [G, Function.comp_def, Real.norm_eq_abs] using (hcb (H z)).1
    _ = 2 * c + c * D := by ring

noncomputable local instance numeratorFirstNormed (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] : NormedAddCommGroup (E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup

-- Integrating the pointwise product rule preserves the normalizing cancellation.
private theorem integral_product_derivative {E Ω : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace Ω] (μ : Measure Ω)
    (q : E → ℝ) (F N : E → Ω → ℝ) (x : E)
    (hq : DifferentiableAt ℝ q x)
    (hF : ∀ a, DifferentiableAt ℝ (fun y => F y a) x)
    (heq : ∀ y a, N y a = q y * F y a)
    (hi : Integrable (F x) μ)
    (hd : Integrable (fun a => fderiv ℝ (fun y => F y a) x) μ) :
    Integrable (fun a => fderiv ℝ (fun y => N y a) x) μ ∧
    (∫ a, fderiv ℝ (fun y => N y a) x ∂μ) =
      q x • (∫ a, fderiv ℝ (fun y => F y a) x ∂μ) +
        (∫ a, F x a ∂μ) • fderiv ℝ q x := by
  -- Differentiate the identity before integrating, so both terms inherit integrability.
  have hpoint (a : Ω) : fderiv ℝ (fun y => N y a) x =
      q x • fderiv ℝ (fun y => F y a) x + F x a • fderiv ℝ q x := by
    have he : (fun y => N y a) = q * (fun y => F y a) := funext fun y => heq y a
    rw [he, fderiv_mul hq (hF a)]
  have hfirst : Integrable (fun a => q x • fderiv ℝ (fun y => F y a) x) μ :=
    hd.smul (q x)
  have hsecond : Integrable (fun a => F x a • fderiv ℝ q x) μ := hi.smul_const _
  refine ⟨?_, ?_⟩
  · have hh := hfirst.add hsecond
    convert hh using 1
    funext a
    exact hpoint a
  · simp_rw [hpoint]
    rw [integral_add hfirst hsecond, integral_smul, integral_smul_const]

/-- The actual finite-start backward test and its spatial derivative have
a common exponential bound after Whittaker weighting, uniformly down to
zero duration. This is the gradient estimate for the spatial cutoff in
O'Connell, Section 8, using the fixed-time exchange in
`exists_finite_start_toda_row_lift_transition_c2`. -/
theorem toda_row_lift_weighted_backward_gradient_bound (n : ℕ)
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun u w => w u) W.toMeasure)
    (f : TodaState (n + 1) × TodaState n → ℝ)
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) :
    let ψ := Classical.choose (exists_finite_start_toda_row_lift_stopped_mesh n)
    let P := Classical.choose (toda_row_lift_joint_semigroup_dynkin n W hW)
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (t : ℝ≥0) z,
      Integrable f (P t z) ∧
      ψ z.2 * (|∫ y, f y ∂P t z| + ‖fderiv ℝ (fun x => ∫ y, f y ∂P t x) z‖) ≤
        B * Real.exp ‖z.2‖ := by
  classical
  intro ψ P
  let E := TodaState (n + 1) × TodaState n
  let Ω := InputPaths n × C(ℝ≥0, ℝ)
  let μ := (brownianInputLaw n W).prod W.toMeasure
  have h₀ := Classical.choose_spec (exists_finite_start_toda_row_lift_transition_c2 n)
  have hv := (Classical.choose_spec (exists_finite_start_toda_row_lift_stopped_mesh n)).2.1
  -- Uniqueness identifies the exchange's Whittaker normalization with the backward equation's.
  have hψ : Classical.choose (exists_finite_start_toda_row_lift_transition_c2 n) = ψ :=
    funext fun x => (existsUnique_whittaker_value n x).unique (h₀.2.1 x) (hv x)
  have hs : ContDiff ℝ ∞ ψ := hψ ▸ h₀.1
  have hf₂ : ContDiff ℝ 2 f := hf.of_le (by simp)
  obtain ⟨C, hC, htest⟩ := toda_row_lift_backward_test_uniform_bound n W hW f hf₂ hfc
  obtain ⟨B, hB, hvaluebound⟩ := toda_row_lift_weighted_backward_value_bound n W hW f hf₂ hfc
  obtain ⟨A, hA, hnum⟩ := toda_row_lift_numerator_derivative_bound n ψ hs f hf₂ hfc
  obtain ⟨D, hD, hgrowth⟩ := whittaker_values_exp_growth n
  refine ⟨A + (B + C * D), by positivity, ?_⟩
  intro t z
  let p (a : Ω) : C(Set.Iic t, EuclideanSpace ℝ (Fin (n + 1))) :=
    ⟨fun u => WithLp.toLp 2 (fun i => a.1 i u.1),
      (PiLp.continuous_toLp 2 (fun _ : Fin (n + 1) => ℝ)).comp
        (continuous_pi fun i => (a.1 i).continuous.comp continuous_subtype_val)⟩
  let H (x : E) (a : Ω) :=
    (Classical.choose (exists_toda_row_lift_path n) t x.1
      (p a + ContinuousMap.const (Set.Iic t) (WithLp.toLp 2 x.2))
      (scalarArc 0 t a.2) ⟨t, le_rfl⟩, fun i => x.2 i + p a ⟨t, le_rfl⟩ i)
  let J (x : E) (a : Ω) := Real.exp (-(∫ r : ℝ in 0..(t : ℝ), ∑ i : Fin n,
    Real.exp ((x.2 i.succ + a.1 i.succ r.toNNReal) -
      (x.2 i.castSucc + a.1 i.castSucc r.toNNReal))))
  let q : E → ℝ := ψ ∘ Prod.snd
  let N (x : E) (a : Ω) := J x a * (ψ (H x a).2 * f (H x a))
  let F (x : E) (a : Ω) := (q x)⁻¹ * J x a * (ψ (H x a).2 * f (H x a))
  let V (x : E) := ∫ y, f y ∂P t x
  -- Match the translated prefix in the exchange to the affine endpoint operator.
  have hprefix (x : TodaState n) (a : Ω) :
      (⟨fun u => WithLp.toLp 2 (fun i => x i + a.1 i (0 + u.1)),
        (PiLp.continuous_toLp 2 (fun _ : Fin (n + 1) => ℝ)).comp
          (continuous_pi fun i => continuous_const.add
            ((a.1 i).continuous.comp (continuous_const.add continuous_subtype_val)))⟩ :
              C(Set.Iic t, EuclideanSpace ℝ (Fin (n + 1)))) =
        p a + ContinuousMap.const (Set.Iic t) (WithLp.toLp 2 x) := by
    apply ContinuousMap.ext
    intro u
    ext i
    change x i + a.1 i (0 + u.1) = a.1 i u.1 + x i
    rw [zero_add, add_comm]
  -- Transfer the fixed-time value and derivative exchanges to the actual kernel.
  have hex := (Classical.choose_spec (h₀.2.2 W hW)).2.2.2.2 t f hf₂ hfc
  rw [toda_row_lift_spatial_time_kernel_eq n W hW] at hex
  simp only [hψ, hprefix] at hex
  have hi : Integrable (F z) μ := (hex.2.1 z).2.1
  have hd : Integrable (fun a => fderiv ℝ (fun x => F x a) z) μ := (hex.2.1 z).2.2.1
  have hvalue : V z = ∫ a, F z a ∂μ := hex.2.2.1 z
  have hgradient : fderiv ℝ V z = ∫ a, fderiv ℝ (fun x => F x a) z ∂μ :=
    hex.2.2.2.2.1 z
  -- Positivity lets the pointwise product rule cancel the Whittaker denominator.
  have hp (x : E) : 0 < q x := (hv x.2).2.1
  have hqψ := hs.differentiable (by simp)
  have hq : DifferentiableAt ℝ q z := (hqψ z.2).comp z differentiableAt_snd
  have hF (a : Ω) : DifferentiableAt ℝ (fun x => F x a) z := by
    obtain ⟨b, _, hb⟩ := toda_normalized_integrand_bounds n t ψ hs hv f hf₂ hfc z
    have hsmooth := (hb (p a) (scalarArc 0 t a.2) a.1).1
    simpa only [F, q, J, H, Function.comp_def] using
      (hsmooth.differentiable (by norm_num) z)
  have hcancel (x : E) (a : Ω) : N x a = q x * F x a := by
    dsimp only [N, F]
    rw [← mul_assoc (q x), ← mul_assoc (q x), mul_inv_cancel₀ (hp x).ne', one_mul]
  obtain ⟨hnint, hprod⟩ := integral_product_derivative μ q F N z hq hF hcancel hi hd
  rw [← hvalue, ← hgradient] at hprod
  -- Integrate the uniform numerator estimate under the Brownian probability law.
  let L := fun a => fderiv ℝ (fun x => N x a) z
  have hL : ‖∫ a, L a ∂μ‖ ≤ A := calc
    _ ≤ ∫ a, ‖L a‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ _ : Ω, A ∂μ := integral_mono hnint.norm (integrable_const A)
      (fun a => (hnum t (p a) (scalarArc 0 t a.2) a.1 z).2)
    _ = A := by rw [integral_const, probReal_univ, one_smul]
  -- Pull the Whittaker derivative bound back through the lower projection.
  have hqbound : ‖fderiv ℝ q z‖ ≤ D * Real.exp ‖z.2‖ := by
    rw [show q = ψ ∘ Prod.snd from rfl, fderiv_comp z (hqψ z.2) differentiableAt_snd, fderiv_snd]
    calc
      _ ≤ ‖fderiv ℝ ψ z.2‖ * ‖ContinuousLinearMap.snd ℝ (TodaState (n + 1)) (TodaState n)‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (D * Real.exp ‖z.2‖) * 1 :=
        mul_le_mul (hgrowth ψ hv z.2).2 (ContinuousLinearMap.norm_snd_le ℝ _ _)
          (norm_nonneg _) (mul_nonneg hD (Real.exp_nonneg _))
      _ = _ := mul_one _
  have hV : |V z| ≤ C := (htest t z).2
  -- Subtract the normalization derivative and bound it using the Markov test bound.
  have hweighted : q z * ‖fderiv ℝ V z‖ ≤ A + C * (D * Real.exp ‖z.2‖) := calc
    _ = ‖q z • fderiv ℝ V z‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hp z)]
    _ = ‖(∫ a, L a ∂μ) - V z • fderiv ℝ q z‖ := by
      rw [show (∫ a, L a ∂μ) = _ from hprod, add_sub_cancel_right]
    _ ≤ ‖∫ a, L a ∂μ‖ + ‖V z • fderiv ℝ q z‖ := norm_sub_le _ _
    _ ≤ A + C * (D * Real.exp ‖z.2‖) := by
      rw [norm_smul, Real.norm_eq_abs]
      exact add_le_add hL (mul_le_mul hV hqbound (norm_nonneg _) hC)
  -- Combine the value and gradient estimates using exp of the state norm at least one.
  have he : 1 ≤ Real.exp ‖z.2‖ := Real.one_le_exp (norm_nonneg _)
  refine ⟨(hvaluebound t z).1, ?_⟩
  change q z * (|V z| + ‖fderiv ℝ V z‖) ≤ _
  rw [mul_add]
  calc
    _ ≤ B * Real.exp ‖z.2‖ + (A + C * (D * Real.exp ‖z.2‖)) :=
      add_le_add (hvaluebound t z).2 hweighted
    _ = A + (B + C * D) * Real.exp ‖z.2‖ := by ring
    _ ≤ A * Real.exp ‖z.2‖ + (B + C * D) * Real.exp ‖z.2‖ :=
      add_le_add_left (le_mul_of_one_le_right hA he) _
    _ = (A + (B + C * D)) * Real.exp ‖z.2‖ := by ring

end PathLaws.Polymer.OCY
