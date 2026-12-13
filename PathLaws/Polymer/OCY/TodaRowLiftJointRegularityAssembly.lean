module

public import PathLaws.Polymer.OCY.TodaRowLiftJointRegularity

@[expose] public section

/-! # Fixed-time Toda killing fields -/

open MeasureTheory Set
open scoped NNReal ContDiff

namespace PathLaws.Polymer.OCY
open RowLiftAux

/-- The first Fréchet derivative of the killing factor is the finite gap sum
in `hasDerivAt_row_lift_killing_factor_bounds`. -/
theorem toda_killing_first_fderiv_gap_sum (n : ℕ) (t : ℝ≥0)
    (v : InputPaths n) (y h : TodaState n) :
    let K := fun z : TodaState n => Real.exp (-(∫ r : ℝ in 0..(t : ℝ),
      ∑ i : Fin n, Real.exp ((z i.succ + v i.succ r.toNNReal) -
        (z i.castSucc + v i.castSucc r.toNNReal))))
    IntervalIntegrable (fun r : ℝ => ∑ i : Fin n,
      Real.exp ((y i.succ + v i.succ r.toNNReal) -
        (y i.castSucc + v i.castSucc r.toNNReal))) volume 0 (t : ℝ) ∧
    (∀ i : Fin n, IntervalIntegrable (fun r : ℝ =>
      Real.exp ((y i.succ + v i.succ r.toNNReal) -
        (y i.castSucc + v i.castSucc r.toNNReal))) volume 0 (t : ℝ)) ∧
    fderiv ℝ K y h = -K y * ∑ i : Fin n,
      (∫ r : ℝ in 0..(t : ℝ), Real.exp ((y i.succ + v i.succ r.toNNReal) -
        (y i.castSucc + v i.castSucc r.toNNReal))) * (h i.succ - h i.castSucc) := by
  intro K
  refine ⟨(contDiff_toda_killing_factor n t v 2).1 y,
    fun i => ((row_lift_killing_potential_affine n t y h v 0).1 i).1, ?_⟩
  -- Smoothness identifies the Fréchet derivative with the derivative along the line.
  have hd := ((contDiff_toda_killing_factor n t v 2).2.differentiable (by norm_num)) y
  have hl := hd.lineDeriv_eq_fderiv (v := h)
  -- The accepted affine calculation evaluates that line derivative at zero.
  have ha := (hasDerivAt_row_lift_killing_factor_bounds n t y h v 0).2.2.1
  rw [← hl]
  change deriv (fun a : ℝ => K (y + a • h)) 0 = _
  simpa only [K, zero_smul, add_zero, zero_mul, Real.exp_zero, mul_one] using ha.deriv

/-- The first derivative is the literal weighted potential field of
`hasDerivAt_row_lift_killing_factor_bounds` and `row_lift_killing_potential_affine`. -/
theorem toda_killing_first_fderiv_weighted (n : ℕ) (t : ℝ≥0)
    (v : InputPaths n) (y h : TodaState n) :
    let A := ∫ r : ℝ in 0..(t : ℝ), ∑ i : Fin n,
      Real.exp ((y i.succ + v i.succ r.toNNReal) -
        (y i.castSucc + v i.castSucc r.toNNReal))
    IntervalIntegrable (fun r : ℝ => ∑ i : Fin n,
      Real.exp ((y i.succ + v i.succ r.toNNReal) -
        (y i.castSucc + v i.castSucc r.toNNReal))) volume 0 (t : ℝ) ∧
    IntervalIntegrable (fun r : ℝ => ∑ i : Fin n,
      Real.exp ((y i.succ + v i.succ r.toNNReal) -
        (y i.castSucc + v i.castSucc r.toNNReal)) *
        (h i.succ - h i.castSucc)) volume 0 (t : ℝ) ∧
    fderiv ℝ (fun z : TodaState n => Real.exp (-(∫ r : ℝ in 0..(t : ℝ),
      ∑ i : Fin n, Real.exp ((z i.succ + v i.succ r.toNNReal) -
        (z i.castSucc + v i.castSucc r.toNNReal))))) y h =
      -Real.exp (-A) * (∫ r : ℝ in 0..(t : ℝ), ∑ i : Fin n,
        Real.exp ((y i.succ + v i.succ r.toNNReal) -
          (y i.castSucc + v i.castSucc r.toNNReal)) * (h i.succ - h i.castSucc)) := by
  intro A
  -- Each summand is integrable, so its constant gap can be pulled outside.
  have hi (i : Fin n) : IntervalIntegrable (fun r : ℝ =>
      Real.exp ((y i.succ + v i.succ r.toNNReal) -
        (y i.castSucc + v i.castSucc r.toNNReal))) volume 0 (t : ℝ) :=
    ((row_lift_killing_potential_affine n t y h v 0).1 i).1
  refine ⟨(contDiff_toda_killing_factor n t v 2).1 y,
    (row_lift_killing_direction_integrable n t y h v).2.1, ?_⟩
  rw [(toda_killing_first_fderiv_gap_sum n t v y h).2.2]
  rw [intervalIntegral.integral_finsetSum (fun i _ => (hi i).mul_const _)]
  simp only [intervalIntegral.integral_mul_const]
  rfl

/-- The first spatial derivative of the killing factor varies jointly in time
and state, including time zero, by `hasDerivAt_row_lift_killing_factor_bounds`. -/
theorem toda_killing_first_fderiv_joint_continuous (n : ℕ)
    (v : InputPaths n) (h : TodaState n) :
    (∀ (t : ℝ≥0) (y : TodaState n), IntervalIntegrable (fun r : ℝ => ∑ i : Fin n,
      Real.exp ((y i.succ + v i.succ r.toNNReal) -
        (y i.castSucc + v i.castSucc r.toNNReal))) volume 0 (t : ℝ)) ∧
    Continuous (fun q : ℝ≥0 × TodaState n =>
      fderiv ℝ (fun z : TodaState n => Real.exp (-(∫ r : ℝ in 0..(q.1 : ℝ),
        ∑ i : Fin n, Real.exp ((z i.succ + v i.succ r.toNNReal) -
          (z i.castSucc + v i.castSucc r.toNNReal))))) q.2 h) := by
  refine ⟨fun t y => (contDiff_toda_killing_factor n t v 2).1 y, ?_⟩
  -- The fixed-time identity transfers the moving weighted integral continuity.
  convert (row_lift_moving_killing_fields_continuous n v h).2.2 using 1
  funext q
  exact (toda_killing_first_fderiv_weighted n q.1 v q.2 h).2.2

/-- The weighted gap potential has the Fréchet derivative obtained by
termwise differentiation of `row_lift_killing_potential_affine`. -/
theorem toda_weighted_potential_fderiv (n : ℕ) (t : ℝ≥0)
    (v : InputPaths n) (c : Fin n → ℝ) (y k : TodaState n) :
    let D := fun z : TodaState n => ∫ r : ℝ in 0..(t : ℝ), ∑ i : Fin n,
      Real.exp ((z i.succ + v i.succ r.toNNReal) -
        (z i.castSucc + v i.castSucc r.toNNReal)) * c i
    (∀ z : TodaState n, IntervalIntegrable (fun r : ℝ => ∑ i : Fin n,
      Real.exp ((z i.succ + v i.succ r.toNNReal) -
        (z i.castSucc + v i.castSucc r.toNNReal)) * c i) volume 0 (t : ℝ)) ∧
    IntervalIntegrable (fun r : ℝ => ∑ i : Fin n,
      Real.exp ((y i.succ + v i.succ r.toNNReal) -
        (y i.castSucc + v i.castSucc r.toNNReal)) *
          (c i * (k i.succ - k i.castSucc))) volume 0 (t : ℝ) ∧
    Differentiable ℝ D ∧
    fderiv ℝ D y k = ∫ r : ℝ in 0..(t : ℝ), ∑ i : Fin n,
      Real.exp ((y i.succ + v i.succ r.toNNReal) -
        (y i.castSucc + v i.castSucc r.toNNReal)) *
          (c i * (k i.succ - k i.castSucc)) := by
  intro D
  let w := fun i : Fin n => ∫ r : ℝ in 0..(t : ℝ),
    Real.exp ((v i.succ r.toNNReal) - (v i.castSucc r.toNNReal))
  -- Pull each initial gap out of the integral to obtain a finite smooth sum.
  have hs (d : Fin n → ℝ) (z : TodaState n) :
      (∫ r : ℝ in 0..(t : ℝ), ∑ i : Fin n,
        Real.exp ((z i.succ + v i.succ r.toNNReal) -
          (z i.castSucc + v i.castSucc r.toNNReal)) * d i) =
      ∑ i : Fin n, w i * Real.exp (z i.succ - z i.castSucc) * d i := by
    have hi (i : Fin n) : IntervalIntegrable (fun r : ℝ =>
        Real.exp ((v i.succ r.toNNReal) - (v i.castSucc r.toNNReal))) volume 0 (t : ℝ) :=
      by simpa only [Pi.zero_apply, zero_add] using ((row_lift_killing_potential_affine n t 0 z v 1).1 i).1
    have he (i : Fin n) (r : ℝ) :
        Real.exp ((z i.succ + v i.succ r.toNNReal) -
          (z i.castSucc + v i.castSucc r.toNNReal)) =
        Real.exp (v i.succ r.toNNReal - v i.castSucc r.toNNReal) *
          Real.exp (z i.succ - z i.castSucc) := by
      rw [← Real.exp_add]
      congr 1
      ring
    simp_rw [he]
    rw [intervalIntegral.integral_finsetSum (fun i _ => ((hi i).mul_const _).mul_const _)]
    simp only [intervalIntegral.integral_mul_const]
    rfl
  -- Differentiate the finite sum of exponentials of linear coordinate gaps.
  let L := fun i : Fin n => ((ContinuousLinearMap.proj i.succ : TodaState n →L[ℝ] ℝ) -
    ContinuousLinearMap.proj i.castSucc : TodaState n →L[ℝ] ℝ)
  have hd (z : TodaState n) : HasFDerivAt D
      (∑ i : Fin n, c i • (w i • (Real.exp (L i z) • L i))) z := by
    rw [show D = (fun x => ∑ i : Fin n, w i * Real.exp (L i x) * c i) from funext (hs c)]
    exact HasFDerivAt.fun_sum fun i _ => (((L i).hasFDerivAt.exp.const_mul (w i)).mul_const (c i))
  -- Return to the moving integral with the two gap weights multiplied.
  refine ⟨(row_lift_moving_weighted_potential_continuous n v c).1 t,
    (row_lift_moving_weighted_potential_continuous n v
      (fun i => c i * (k i.succ - k i.castSucc))).1 t y,
    fun z => (hd z).differentiableAt, ?_⟩
  rw [(hd y).fderiv, hs (fun i => c i * (k i.succ - k i.castSucc)) y]
  simp only [sum_apply, smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  change c i * (w i * (Real.exp (L i y) * (L i k))) = _
  simp only [L, sub_apply, ContinuousLinearMap.proj_apply]
  ring

/-- The mixed second Fréchet derivative is the moving weighted field of
`contDiff_toda_killing_factor` and `row_lift_killing_potential_affine`. -/
theorem toda_killing_mixed_fderiv_weighted (n : ℕ) (t : ℝ≥0)
    (v : InputPaths n) (y h k : TodaState n) :
    let A := ∫ r : ℝ in 0..(t : ℝ), ∑ i : Fin n,
      Real.exp ((y i.succ + v i.succ r.toNNReal) -
        (y i.castSucc + v i.castSucc r.toNNReal))
    let D := fun l : TodaState n => ∫ r : ℝ in 0..(t : ℝ), ∑ i : Fin n,
      Real.exp ((y i.succ + v i.succ r.toNNReal) -
        (y i.castSucc + v i.castSucc r.toNNReal)) * (l i.succ - l i.castSucc)
    let E := ∫ r : ℝ in 0..(t : ℝ), ∑ i : Fin n,
      Real.exp ((y i.succ + v i.succ r.toNNReal) -
        (y i.castSucc + v i.castSucc r.toNNReal)) *
          ((h i.succ - h i.castSucc) * (k i.succ - k i.castSucc))
    IntervalIntegrable (fun r : ℝ => ∑ i : Fin n,
      Real.exp ((y i.succ + v i.succ r.toNNReal) -
        (y i.castSucc + v i.castSucc r.toNNReal))) volume 0 (t : ℝ) ∧
    (∀ l : TodaState n, IntervalIntegrable (fun r : ℝ => ∑ i : Fin n,
      Real.exp ((y i.succ + v i.succ r.toNNReal) -
        (y i.castSucc + v i.castSucc r.toNNReal)) *
          (l i.succ - l i.castSucc)) volume 0 (t : ℝ)) ∧
    IntervalIntegrable (fun r : ℝ => ∑ i : Fin n,
      Real.exp ((y i.succ + v i.succ r.toNNReal) -
        (y i.castSucc + v i.castSucc r.toNNReal)) *
          ((h i.succ - h i.castSucc) * (k i.succ - k i.castSucc))) volume 0 (t : ℝ) ∧
    fderiv ℝ (fun z => fderiv ℝ (fun x : TodaState n => Real.exp (-(∫ r : ℝ in 0..(t : ℝ),
      ∑ i : Fin n, Real.exp ((x i.succ + v i.succ r.toNNReal) -
        (x i.castSucc + v i.castSucc r.toNNReal))))) z h) y k =
      Real.exp (-A) * (D h * D k - E) := by
  intro A D E
  let K := fun z : TodaState n => Real.exp (-(∫ r : ℝ in 0..(t : ℝ),
    ∑ i : Fin n, Real.exp ((z i.succ + v i.succ r.toNNReal) -
      (z i.castSucc + v i.castSucc r.toNNReal))))
  let B := fun z : TodaState n => ∫ r : ℝ in 0..(t : ℝ), ∑ i : Fin n,
    Real.exp ((z i.succ + v i.succ r.toNNReal) -
      (z i.castSucc + v i.castSucc r.toNNReal)) * (h i.succ - h i.castSucc)
  have hw := toda_weighted_potential_fderiv n t v
    (fun i => h i.succ - h i.castSucc) y k
  refine ⟨(row_lift_killing_direction_integrable n t y h v).1,
    fun l => (row_lift_moving_weighted_potential_continuous n v
      (fun i => l i.succ - l i.castSucc)).1 t y, hw.2.1, ?_⟩
  -- Replace the first derivative everywhere by its weighted-integral formula.
  have he : (fun z => fderiv ℝ K z h) = fun z => -K z * B z := by
    funext z
    exact (toda_killing_first_fderiv_weighted n t v z h).2.2
  change fderiv ℝ (fun z => fderiv ℝ K z h) y k = _
  rw [he]
  -- Apply the Fréchet product rule and the weighted finite-sum derivative.
  have hK : DifferentiableAt ℝ K y :=
    ((contDiff_toda_killing_factor n t v 2).2.differentiable (by norm_num)) y
  rw [fderiv_fun_mul (c := fun z => -K z) (d := B) hK.neg (hw.2.2.1 y)]
  simp only [add_apply, smul_apply, smul_eq_mul]
  change -K y * fderiv ℝ B y k + B y * (fderiv ℝ (-K) y) k = _
  rw [fderiv_neg, neg_apply]
  rw [(toda_killing_first_fderiv_weighted n t v y k).2.2, hw.2.2.2]
  change -Real.exp (-A) * E + D h * -(-Real.exp (-A) * D k) = _
  ring

/-- The mixed spatial derivative of the killing factor is jointly continuous,
including at zero, by `row_lift_killing_potential_affine` and `contDiff_toda_killing_factor`. -/
theorem toda_killing_mixed_fderiv_joint_continuous (n : ℕ)
    (v : InputPaths n) (h k : TodaState n) :
    (∀ (t : ℝ≥0) (y : TodaState n), IntervalIntegrable (fun r : ℝ => ∑ i : Fin n,
      Real.exp ((y i.succ + v i.succ r.toNNReal) -
        (y i.castSucc + v i.castSucc r.toNNReal))) volume 0 (t : ℝ)) ∧
    Continuous (fun q : ℝ≥0 × TodaState n =>
      fderiv ℝ (fun z => fderiv ℝ (fun x : TodaState n => Real.exp
        (-(∫ r : ℝ in 0..(q.1 : ℝ), ∑ i : Fin n,
          Real.exp ((x i.succ + v i.succ r.toNNReal) -
            (x i.castSucc + v i.castSucc r.toNNReal))))) z h) q.2 k) := by
  refine ⟨fun t y => (contDiff_toda_killing_factor n t v 2).1 y, ?_⟩
  -- Transfer the continuous mixed integral field through the fixed-time identity.
  convert (row_lift_moving_killing_mixed_field_continuous n v h k).2 using 1
  funext q
  exact (toda_killing_mixed_fderiv_weighted n q.1 v q.2 h k).2.2.2

/-- The common Brownian-driver integrand in
`exists_finite_start_toda_row_lift_transition_c2` has one neighborhood bound
for all nonnegative stop times and all drivers. -/
theorem toda_common_driver_uniform_time_bounds (n : ℕ)
    (ψ : TodaState n → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hv : ∀ y, whittaker_value n y (ψ y))
    (F : TodaState (n + 1) × TodaState n → ℝ)
    (hF : ContDiff ℝ 2 F) (hFc : HasCompactSupport F) :
    let E := TodaState (n + 1) × TodaState n
    let Ω := InputPaths n × C(ℝ≥0, ℝ)
    let S := fun (t : ℝ≥0) (y : TodaState n) (v : InputPaths n) =>
      (⟨fun u => WithLp.toLp 2 (fun i => y i + v i (0 + u.1)),
        (PiLp.continuous_toLp 2 (fun _ : Fin (n + 1) => ℝ)).comp
          (continuous_pi fun i => continuous_const.add
            ((v i).continuous.comp (continuous_const.add continuous_subtype_val)))⟩ :
              C(Iic t, EuclideanSpace ℝ (Fin (n + 1))))
    let H := fun (t : ℝ≥0) (z : E) (a : Ω) =>
      (Classical.choose (exists_toda_row_lift_path n) t z.1 (S t z.2 a.1)
        (scalarArc 0 t a.2) ⟨t, le_rfl⟩, fun i => z.2 i + a.1 i t)
    let f := fun (t : ℝ≥0) (z : E) (a : Ω) => (ψ z.2)⁻¹ *
      Real.exp (-(∫ r : ℝ in 0..(t : ℝ), ∑ i : Fin n,
        Real.exp ((z.2 i.succ + a.1 i.succ r.toNNReal) -
          (z.2 i.castSucc + a.1 i.castSucc r.toNNReal)))) * (ψ (H t z a).2 * F (H t z a))
    ∀ x : E, ∃ b : ℝ, 0 ≤ b ∧ ∀ (t : ℝ≥0) (a : Ω),
      ContDiff ℝ 2 (fun z => f t z a) ∧ ∀ z ∈ Metric.closedBall x 1,
        IntervalIntegrable (fun r : ℝ => ∑ i : Fin n,
          Real.exp ((z.2 i.succ + a.1 i.succ r.toNNReal) -
            (z.2 i.castSucc + a.1 i.castSucc r.toNNReal))) volume 0 (t : ℝ) ∧
        ‖f t z a‖ ≤ b ∧ ‖fderiv ℝ (fun z => f t z a) z‖ ≤ b ∧
        ‖fderiv ℝ (fderiv ℝ (fun z => f t z a)) z‖ ≤ b := by
  intro E Ω S H f x
  obtain ⟨b, hb, hbound⟩ := toda_normalized_integrand_uniform_time_bounds n ψ hψ hv F hF hFc x
  refine ⟨b, hb, ?_⟩
  intro t a
  -- Restriction of the common driver is the affine prefix used in the bound.
  let p : C(Iic t, EuclideanSpace ℝ (Fin (n + 1))) :=
    ⟨fun u => WithLp.toLp 2 (fun i => a.1 i u.1),
      (PiLp.continuous_toLp 2 (fun _ : Fin (n + 1) => ℝ)).comp
        (continuous_pi fun i => (a.1 i).continuous.comp continuous_subtype_val)⟩
  have hp (y : TodaState n) : S t y a.1 =
      p + ContinuousMap.const (Iic t) (WithLp.toLp 2 y) := by
    ext u i
    change y i + a.1 i (0 + u.1) = a.1 i u.1 + y i
    rw [zero_add, add_comm]
  -- Substitute the affine prefix before taking either spatial derivative.
  simpa only [f, H, hp, p, ContinuousMap.coe_mk, WithLp.ofLp_toLp] using
    hbound t p (scalarArc 0 t a.2) a.1

/-- Prefix consistency in `toda_row_lift_joint_path_prefix_apply` gives joint
continuity of the two spatial derivatives of the normalized common-driver
integrand in `exists_finite_start_toda_row_lift_transition_c2`, through time zero. -/
theorem toda_common_driver_derivatives_joint_continuous (n : ℕ)
    (a : InputPaths n × C(ℝ≥0, ℝ)) (ψ : TodaState n → ℝ)
    (hψ : ContDiff ℝ ∞ ψ) (hv : ∀ y, whittaker_value n y (ψ y))
    (F : TodaState (n + 1) × TodaState n → ℝ) (hF : ContDiff ℝ 2 F) :
    let E := TodaState (n + 1) × TodaState n
    let S := fun (t : ℝ≥0) (y : TodaState n) =>
      (⟨fun u => WithLp.toLp 2 (fun i => y i + a.1 i (0 + u.1)),
        (PiLp.continuous_toLp 2 (fun _ : Fin (n + 1) => ℝ)).comp
          (continuous_pi fun i => continuous_const.add
            ((a.1 i).continuous.comp (continuous_const.add continuous_subtype_val)))⟩ :
          C(Iic t, EuclideanSpace ℝ (Fin (n + 1))))
    let H := fun (t : ℝ≥0) (z : E) =>
      (Classical.choose (exists_toda_row_lift_path n) t z.1 (S t z.2)
        (scalarArc 0 t a.2) ⟨t, le_rfl⟩, fun i => z.2 i + a.1 i t)
    let A := fun (z : E) (r : ℝ) => ∑ i : Fin n,
      Real.exp ((z.2 i.succ + a.1 i.succ r.toNNReal) -
        (z.2 i.castSucc + a.1 i.castSucc r.toNNReal))
    let f := fun (t : ℝ≥0) (z : E) =>
      (ψ z.2)⁻¹ * Real.exp (-(∫ r : ℝ in 0..(t : ℝ), A z r)) *
        (ψ (H t z).2 * F (H t z))
    (∀ (t : ℝ≥0) z, IntervalIntegrable (A z) volume 0 (t : ℝ)) ∧
    Continuous (fun q : ℝ≥0 × E => fderiv ℝ (f q.1) q.2) ∧
    Continuous (fun q : ℝ≥0 × E => fderiv ℝ (fderiv ℝ (f q.1)) q.2) := by
  intro E S H A f
  let R := fun z : E => (ψ z.2)⁻¹
  let K := fun (t : ℝ≥0) (y : TodaState n) => Real.exp (-(∫ r : ℝ in 0..(t : ℝ),
    ∑ i : Fin n, Real.exp ((y i.succ + a.1 i.succ r.toNNReal) -
      (y i.castSucc + a.1 i.castSucc r.toNNReal))))
  let G := fun z : E => ψ z.2 * F z
  have hR : ContDiff ℝ 2 R := (toda_whittaker_reciprocal_local_bounds n ψ hψ hv).1
  have hG : ContDiff ℝ 2 G := ((hψ.of_le (by simp)).comp contDiff_snd).mul hF
  have hK (t : ℝ≥0) : ContDiff ℝ 2 (K t) := (contDiff_toda_killing_factor n t a.1 2).2
  refine ⟨fun t z => (contDiff_toda_killing_factor n t a.1 2).1 z.2, ?_⟩
  -- Work near an arbitrary time, with a strictly longer common horizon.
  have hj (q₀ : ℝ≥0 × E) (h k : E) :
      ContinuousAt (fun q : ℝ≥0 × E => fderiv ℝ (f q.1) q.2 h) q₀ ∧
      ContinuousAt (fun q : ℝ≥0 × E =>
        fderiv ℝ (fderiv ℝ (f q.1)) q.2 k h) q₀ := by
    let T := q₀.1 + 1
    let u := fun t : ℝ≥0 => (⟨min t T, min_le_right _ _⟩ : Iic T)
    let p : C(Iic T, EuclideanSpace ℝ (Fin (n + 1))) :=
      ⟨fun r => WithLp.toLp 2 (fun i => a.1 i r.1),
        (PiLp.continuous_toLp 2 (fun _ : Fin (n + 1) => ℝ)).comp
          (continuous_pi fun i => (a.1 i).continuous.comp continuous_subtype_val)⟩
    let w := scalarArc 0 T a.2
    let B := fun r : Iic T => fun z : E =>
      (Classical.choose (exists_toda_row_lift_path n) T z.1
        (p + ContinuousMap.const (Iic T) (WithLp.toLp 2 z.2)) w r,
        fun i => z.2 i + p r i)
    have hB (t : ℝ≥0) (ht : t ≤ T) : B (u t) = H t := by
      -- Restrict the same Brownian inputs and identify the whole spatial map.
      have hmin : u t = ⟨t, ht⟩ := Subtype.ext (min_eq_left ht)
      rw [hmin]
      funext z
      have hp : S T z.2 = p + ContinuousMap.const (Iic T) (WithLp.toLp 2 z.2) := by
        ext r i
        change z.2 i + a.1 i (0 + r.1) = a.1 i r.1 + z.2 i
        rw [zero_add, add_comm]
      apply Prod.ext
      · change Classical.choose (exists_toda_row_lift_path n) T z.1 _ w ⟨t, ht⟩ = _
        rw [← hp]
        have hc (L : ℝ≥0) (htL : t ≤ L) :
            Classical.choose (exists_toda_row_lift_path n) L z.1 (S L z.2)
              (scalarArc 0 L a.2) ⟨t, htL⟩ = (H t z).1 := by
          obtain ⟨d, rfl⟩ := exists_add_of_le htL
          exact congrArg Prod.fst (toda_row_lift_joint_path_prefix_apply n t d z a ⟨t, le_rfl⟩)
        exact hc T ht
      · rfl
    let D := fun r : Iic T => G ∘ B r
    let V := fun q : ℝ≥0 × E => (q.2, u q.1)
    have hV : Continuous V := continuous_snd.prodMk
      ((continuous_fst.min continuous_const).subtype_mk _)
    -- The terminal chain rule uses the evaluated row jets and the affine lower row.
    let U := fun z : E => Classical.choose (exists_toda_row_lift_path n) T z.1
      (p + ContinuousMap.const (Iic T) (WithLp.toLp 2 z.2)) w
    have hp : ContDiff ℝ 2 (fun z : E => p + ContinuousMap.const (Iic T) (WithLp.toLp 2 z.2)) :=
      contDiff_const.add ((ContinuousLinearMap.const ℝ (Iic T)).contDiff.comp
        ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (n + 1) => ℝ)).symm.contDiff.comp contDiff_snd))
    have hU' : ContDiff ℝ 2 U := (contDiff_chosen_toda_row_lift n T 2).comp
      (contDiff_fst.prodMk (hp.prodMk contDiff_const))
    have hU (r : Iic T) : ContDiff ℝ 2 (fun z : E => (B r z).1) :=
      (ContinuousMap.evalCLM ℝ r : C(Iic T, TodaState (n + 1)) →L[ℝ] TodaState (n + 1)).contDiff.comp hU'
    have hlow (r : Iic T) : ContDiff ℝ 2 (fun z : E => z.2 + (fun i => p r i)) :=
      contDiff_snd.add contDiff_const
    have hfirst (r : Iic T) (z l : E) : fderiv ℝ (B r) z l =
        (fderiv ℝ (fun x => (B r x).1) z l, l.2) := by
      rw [show B r = (fun x => ((B r x).1, x.2 + (fun i => p r i))) from rfl,
        DifferentiableAt.fderiv_prodMk ((hU r).differentiable (by norm_num) z)
          ((hlow r).differentiable (by norm_num) z)]
      simp only [ContinuousLinearMap.prod_apply, fderiv_add_const]
      rw [fderiv_snd]
      rfl
    have hterm (l m : E) :
        Continuous (fun q : E × Iic T => fderiv ℝ (D q.2) q.1 l) ∧
        Continuous (fun q : E × Iic T =>
          fderiv ℝ (fun z => fderiv ℝ (D q.2) z l) q.1 m) := by
      have he (q : E × Iic T) := toda_terminal_chain_directional_fields (H := B q.2)
        ((hU q.2).prodMk (hlow q.2)) hG q.1 l m
      have hmix (r : Iic T) (z : E) :
          fderiv ℝ (fun x => fderiv ℝ (B r) x l) z m =
            (fderiv ℝ (fun x => fderiv ℝ (fun y => (B r y).1) x l) z m, 0) := by
        simp_rw [hfirst]
        have hd : ContDiff ℝ 1 (fun x : E => fderiv ℝ (fun y => (B r y).1) x l) :=
          ((hU r).contDiff_fderiv_apply (m := 1) (by norm_num)).comp (contDiff_id.prodMk contDiff_const)
        rw [DifferentiableAt.fderiv_prodMk (hd.differentiable (by norm_num) z) (differentiableAt_const l.2)]
        simp only [ContinuousLinearMap.prod_apply, fderiv_const_apply, zero_apply]
      simp only [hfirst] at he hmix
      simp only [hmix] at he
      exact ⟨by convert (toda_row_lift_common_horizon_terminal_chain_continuous n T p w ψ
          (hψ.of_le (by simp)) F hF l m).1 using 1; exact funext fun q => (he q).1,
        by convert (toda_row_lift_common_horizon_terminal_chain_continuous n T p w ψ
          (hψ.of_le (by simp)) F hF l m).2 using 1; exact funext fun q => (he q).2⟩
    let J := fun (t : ℝ≥0) (z : E) => R z * K t z.2 * D (u t) z
    -- The two products describe identical spatial slices near the chosen time.
    have hEq : ∀ᶠ q : ℝ≥0 × E in nhds q₀, J q.1 = f q.1 := by
      filter_upwards [continuous_fst.continuousAt.eventually_le_const
        (show q₀.1 < T from lt_add_of_pos_right _ zero_lt_one)] with q hq
      dsimp only [J, f, D, Function.comp_def]
      rw [hB q.1 hq]
    have hD (t : ℝ≥0) : ContDiff ℝ 2 (D (u t)) := hG.comp ((hU (u t)).prodMk (hlow (u t)))
    have hProduct (q : ℝ≥0 × E) := toda_normalized_product_directional_fields (R := R)
      (K := K q.1 ∘ Prod.snd) (G := D (u q.1)) hR ((hK q.1).comp contDiff_snd) (hD q.1) q.2 h k
    have hEval (t : ℝ≥0) (z : E) :
        fderiv ℝ (fun x => fderiv ℝ (J t) x h) z k = fderiv ℝ (fderiv ℝ (J t)) z k h := by
      have hs : ContDiff ℝ 2 (J t) := (hR.mul ((hK t).comp contDiff_snd)).mul (hD t)
      exact congrArg (fun L => L k) (((ContinuousLinearMap.apply ℝ ℝ h).hasFDerivAt.comp z
        ((hs.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) z).hasFDerivAt).fderiv)
    -- The projection transports the weighted first and mixed killing fields.
    have hk₁ (t : ℝ≥0) (z l : E) :
        fderiv ℝ (K t ∘ Prod.snd) z l = fderiv ℝ (K t) z.2 l.2 := by
      rw [fderiv_comp z ((hK t).differentiable (by norm_num) z.2) differentiable_snd.differentiableAt, fderiv_snd]
      rfl
    have hk₂ (t : ℝ≥0) (z : E) :
        fderiv ℝ (fun x => fderiv ℝ (K t) x.2 h.2) z k =
          fderiv ℝ (fun y => fderiv ℝ (K t) y h.2) z.2 k.2 := by
      have hd : ContDiff ℝ 1 (fun y => fderiv ℝ (K t) y h.2) :=
        ((hK t).contDiff_fderiv_apply (m := 1) (by norm_num)).comp (contDiff_id.prodMk contDiff_const)
      rw [fderiv_fun_comp z (hd.differentiable (by norm_num) z.2)
        differentiable_snd.differentiableAt, fderiv_snd]
      rfl
    have hJ (q : ℝ≥0 × E) := by
      have hj := hProduct q
      simp only [hk₁] at hj
      rw [hk₂ q.1 q.2] at hj
      exact hj
    have hD₀ : Continuous (fun q : ℝ≥0 × E => D (u q.1) q.2) := by
      apply hG.continuous.comp
      apply Continuous.prodMk
      · exact continuous_eval.comp ((hU'.continuous.comp continuous_snd).prodMk hV.snd)
      · exact continuous_pi fun i => ((continuous_apply i).comp
          (show Continuous (fun q : ℝ≥0 × E => q.2.2) from continuous_snd.snd)).add
          (((PiLp.continuous_apply 2 (fun _ : Fin (n + 1) => ℝ) i).comp p.continuous).comp hV.snd)
    have hD₁ (l : E) := (hterm l l).1.comp hV
    have hD₂ := (hterm h k).2.comp hV
    let M := fun q : ℝ≥0 × E => (q.1, q.2.2)
    have hM : Continuous M := continuous_fst.prodMk continuous_snd.snd
    have hK₀ := (row_lift_moving_killing_fields_continuous n a.1 h.2).2.1.comp hM
    have hK₁ (l : E) := (toda_killing_first_fderiv_joint_continuous n a.1 l.2).2.comp hM
    have hK₂ := (toda_killing_mixed_fderiv_joint_continuous n a.1 h.2 k.2).2.comp hM
    have hR₁ (l : E) := (hR.continuous_fderiv_apply (by norm_num)).comp
      (continuous_id.prodMk (continuous_const (y := l)))
    have hR₂ := (((hR.contDiff_fderiv_apply (m := 1) (by norm_num)).comp
      (contDiff_id.prodMk (contDiff_const (c := h)))).continuous_fderiv_apply (by norm_num)).comp
        (continuous_id.prodMk (continuous_const (y := k)))
    have hR₀ : Continuous (fun q : ℝ≥0 × E => R q.2) := hR.continuous.comp continuous_snd
    -- The expanded product fields are continuous sums of continuous factors.
    constructor
    · apply ContinuousAt.congr _ (hEq.mono fun q hq => congrArg (fun g => fderiv ℝ g q.2 h) hq)
      apply Continuous.continuousAt
      simp_rw [show ∀ q : ℝ≥0 × E, fderiv ℝ (J q.1) q.2 h = _ from fun q => (hJ q).1]
      exact (((hR₁ h).comp continuous_snd).mul hK₀ |>.mul hD₀).add
        ((hR₀.mul (hK₁ h)).mul hD₀) |>.add ((hR₀.mul hK₀).mul (hD₁ h))
    · apply ContinuousAt.congr _ (hEq.mono fun q hq =>
        congrArg (fun g => fderiv ℝ (fderiv ℝ g) q.2 k h) hq)
      apply Continuous.continuousAt
      simp_rw [← hEval, show ∀ q : ℝ≥0 × E, fderiv ℝ (fun z => fderiv ℝ (J q.1) z h) q.2 k = _ from fun q => (hJ q).2]
      exact (((hR₂.comp continuous_snd).mul hK₀).mul hD₀).add
        ((hR₀.mul hK₂).mul hD₀) |>.add ((hR₀.mul hK₀).mul hD₂)
        |>.add ((((hR₁ h).comp continuous_snd).mul (hK₁ k)).mul hD₀)
        |>.add ((((hR₁ k).comp continuous_snd).mul (hK₁ h)).mul hD₀)
        |>.add ((((hR₁ h).comp continuous_snd).mul hK₀).mul (hD₁ k))
        |>.add ((((hR₁ k).comp continuous_snd).mul hK₀).mul (hD₁ h))
        |>.add ((hR₀.mul (hK₁ h)).mul (hD₁ k)) |>.add ((hR₀.mul (hK₁ k)).mul (hD₁ h))
  -- Finite-dimensional coordinate evaluations recover the operator topologies.
  refine ⟨continuous_iff_continuousAt.mpr fun q => continuousAt_clm_apply.mpr fun h => (hj q h h).1,
    continuous_iff_continuousAt.mpr fun q => continuousAt_clm_apply.mpr fun k =>
      continuousAt_clm_apply.mpr fun h => (hj q h k).2⟩

end PathLaws.Polymer.OCY
