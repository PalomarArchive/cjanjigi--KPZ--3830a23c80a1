module

public import PathLaws.Polymer.OCY.TodaRowLiftMaxTail

@[expose] public section

/-! # Integrability for the Toda killing potential -/

open MeasureTheory
open scoped NNReal ENNReal

namespace PathLaws.Polymer.OCY

/-- The potential in `row_lift_killing_factor_le_one` and
`row_lift_density_continuous`, and its first and second directional integrands,
are integrable over the literal interval; the potential is nonnegative. -/
theorem row_lift_killing_direction_integrable (n : ℕ) (t : ℝ≥0)
    (y h : TodaState n) (v : InputPaths n) :
    IntervalIntegrable (fun r : ℝ => ∑ i : Fin n,
      Real.exp ((y i.succ + v i.succ r.toNNReal) -
        (y i.castSucc + v i.castSucc r.toNNReal))) volume 0 (t : ℝ) ∧
    IntervalIntegrable (fun r : ℝ => ∑ i : Fin n,
      Real.exp ((y i.succ + v i.succ r.toNNReal) -
        (y i.castSucc + v i.castSucc r.toNNReal)) *
          (h i.succ - h i.castSucc)) volume 0 (t : ℝ) ∧
    IntervalIntegrable (fun r : ℝ => ∑ i : Fin n,
      Real.exp ((y i.succ + v i.succ r.toNNReal) -
        (y i.castSucc + v i.castSucc r.toNNReal)) *
          (h i.succ - h i.castSucc) ^ 2) volume 0 (t : ℝ) ∧
    0 ≤ ∫ r : ℝ in 0..(t : ℝ), ∑ i : Fin n,
      Real.exp ((y i.succ + v i.succ r.toNNReal) -
        (y i.castSucc + v i.castSucc r.toNNReal)) := by
  -- Continuity gives the two weighted interval-integrability certificates.
  refine ⟨(row_lift_killing_factor_le_one n t y v).1, ?_, ?_, ?_⟩
  · exact (show Continuous (fun r : ℝ => ∑ i : Fin n,
      Real.exp ((y i.succ + v i.succ r.toNNReal) -
        (y i.castSucc + v i.castSucc r.toNNReal)) *
          (h i.succ - h i.castSucc)) from by fun_prop).intervalIntegrable _ _
  · exact (show Continuous (fun r : ℝ => ∑ i : Fin n,
      Real.exp ((y i.succ + v i.succ r.toNNReal) -
        (y i.castSucc + v i.castSucc r.toNNReal)) *
          (h i.succ - h i.castSucc) ^ 2) from by fun_prop).intervalIntegrable _ _
  -- Every exponential in the potential is nonnegative.
  · exact intervalIntegral.integral_nonneg_of_forall t.coe_nonneg
      (fun _ => Finset.sum_nonneg fun _ _ => Real.exp_nonneg _)

/-- Each neighboring direction gap in the potential of
`row_lift_killing_factor_le_one` and `row_lift_density_continuous` is
bounded by twice the norm of the initial-state direction. -/
theorem row_lift_killing_direction_gap_bound (n : ℕ) (h : TodaState n) (i : Fin n) :
    |h i.succ - h i.castSucc| ≤ 2 * ‖h‖ := by
  -- Bound the two coordinates separately by the sup norm.
  calc
    |h i.succ - h i.castSucc| ≤ |h i.succ| + |h i.castSucc| := abs_sub _ _
    _ ≤ ‖h‖ + ‖h‖ := add_le_add (norm_le_pi_norm h i.succ)
      (norm_le_pi_norm h i.castSucc)
    _ = 2 * ‖h‖ := by ring


/-- The potential in `row_lift_killing_factor_le_one` and
`row_lift_density_continuous` is a finite sum of nonnegative original gap
integrals multiplied by the exponential of the change in the initial gap. -/
theorem row_lift_killing_potential_affine (n : ℕ) (t : ℝ≥0)
    (y h : TodaState n) (v : InputPaths n) (x : ℝ) :
    (∀ i : Fin n, IntervalIntegrable (fun r : ℝ =>
      Real.exp ((y i.succ + v i.succ r.toNNReal) -
        (y i.castSucc + v i.castSucc r.toNNReal))) volume 0 (t : ℝ) ∧
      0 ≤ ∫ r : ℝ in 0..(t : ℝ),
        Real.exp ((y i.succ + v i.succ r.toNNReal) -
          (y i.castSucc + v i.castSucc r.toNNReal))) ∧
    IntervalIntegrable (fun r : ℝ => ∑ i : Fin n,
      Real.exp (((y + x • h) i.succ + v i.succ r.toNNReal) -
        ((y + x • h) i.castSucc + v i.castSucc r.toNNReal))) volume 0 (t : ℝ) ∧
    (∫ r : ℝ in 0..(t : ℝ), ∑ i : Fin n,
      Real.exp (((y + x • h) i.succ + v i.succ r.toNNReal) -
        ((y + x • h) i.castSucc + v i.castSucc r.toNNReal))) =
      ∑ i : Fin n, (∫ r : ℝ in 0..(t : ℝ),
        Real.exp ((y i.succ + v i.succ r.toNNReal) -
          (y i.castSucc + v i.castSucc r.toNNReal))) *
        Real.exp (x * (h i.succ - h i.castSucc)) := by
  -- The original gap exponentials are continuous and nonnegative.
  have hi (i : Fin n) : IntervalIntegrable (fun r : ℝ =>
      Real.exp ((y i.succ + v i.succ r.toNNReal) -
        (y i.castSucc + v i.castSucc r.toNNReal))) volume 0 (t : ℝ) :=
    (show Continuous (fun r : ℝ => Real.exp
      ((y i.succ + v i.succ r.toNNReal) -
        (y i.castSucc + v i.castSucc r.toNNReal))) from by fun_prop).intervalIntegrable _ _
  refine ⟨fun i => ⟨hi i, intervalIntegral.integral_nonneg_of_forall t.coe_nonneg
    (fun _ => Real.exp_nonneg _)⟩,
    (row_lift_killing_factor_le_one n t (y + x • h) v).1, ?_⟩
  -- Pull the fixed exponential of the direction gap out of each integral.
  have he (i : Fin n) (r : ℝ) :
      Real.exp (((y + x • h) i.succ + v i.succ r.toNNReal) -
        ((y + x • h) i.castSucc + v i.castSucc r.toNNReal)) =
      Real.exp ((y i.succ + v i.succ r.toNNReal) -
        (y i.castSucc + v i.castSucc r.toNNReal)) *
        Real.exp (x * (h i.succ - h i.castSucc)) := by
    rw [← Real.exp_add]
    congr 1
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  simp_rw [he]
  rw [intervalIntegral.integral_finsetSum (fun i _ => (hi i).mul_const _)]
  simp only [intervalIntegral.integral_mul_const]


/-- The first two directional derivatives of the potential from
`row_lift_killing_factor_le_one` and `row_lift_density_continuous` are the
weighted gap sums, with the direction gap and its square respectively. -/
theorem hasDerivAt_row_lift_killing_potential (n : ℕ) (t : ℝ≥0)
    (y h : TodaState n) (v : InputPaths n) (x : ℝ) :
    let w := fun i : Fin n => ∫ r : ℝ in 0..(t : ℝ),
      Real.exp ((y i.succ + v i.succ r.toNNReal) -
        (y i.castSucc + v i.castSucc r.toNNReal))
    let d := fun i : Fin n => h i.succ - h i.castSucc
    (∀ i : Fin n, IntervalIntegrable (fun r : ℝ =>
      Real.exp ((y i.succ + v i.succ r.toNNReal) -
        (y i.castSucc + v i.castSucc r.toNNReal))) volume 0 (t : ℝ)) ∧
    (∀ z : ℝ, IntervalIntegrable (fun r : ℝ => ∑ i : Fin n,
      Real.exp (((y + z • h) i.succ + v i.succ r.toNNReal) -
        ((y + z • h) i.castSucc + v i.castSucc r.toNNReal))) volume 0 (t : ℝ)) ∧
    HasDerivAt (fun z : ℝ => ∫ r : ℝ in 0..(t : ℝ), ∑ i : Fin n,
      Real.exp (((y + z • h) i.succ + v i.succ r.toNNReal) -
        ((y + z • h) i.castSucc + v i.castSucc r.toNNReal)))
      (∑ i : Fin n, w i * Real.exp (x * d i) * d i) x ∧
    HasDerivAt (fun z : ℝ => ∑ i : Fin n, w i * Real.exp (z * d i) * d i)
      (∑ i : Fin n, w i * Real.exp (x * d i) * (d i) ^ 2) x := by
  intro w d
  -- Differentiate each fixed-weight exponential and sum over neighboring gaps.
  have hfirst : HasDerivAt (fun z : ℝ => ∑ i : Fin n, w i * Real.exp (z * d i))
      (∑ i : Fin n, w i * Real.exp (x * d i) * d i) x := by
    have heq : (fun z : ℝ => ∑ i : Fin n, w i * Real.exp (z * d i)) =
        ∑ i : Fin n, (fun z : ℝ => w i * Real.exp (z * d i)) := by
      funext z
      simp only [Finset.sum_apply]
    rw [heq]
    apply HasDerivAt.sum
    intro i _
    simpa only [id_eq, one_mul, mul_comm, mul_left_comm, mul_assoc] using
      (((hasDerivAt_id x).mul_const (d i)).exp.const_mul (w i))
  have hsecond : HasDerivAt (fun z : ℝ => ∑ i : Fin n, w i * Real.exp (z * d i) * d i)
      (∑ i : Fin n, w i * Real.exp (x * d i) * (d i) ^ 2) x := by
    have heq : (fun z : ℝ => ∑ i : Fin n, w i * Real.exp (z * d i) * d i) =
        ∑ i : Fin n, (fun z : ℝ => w i * Real.exp (z * d i) * d i) := by
      funext z
      simp only [Finset.sum_apply]
    rw [heq]
    apply HasDerivAt.sum
    intro i _
    simpa only [id_eq, one_mul, mul_comm, mul_left_comm, mul_assoc, pow_two] using
      ((((hasDerivAt_id x).mul_const (d i)).exp.const_mul (w i)).mul_const (d i))
  -- Transfer the first derivative to the literal potential using the pullout identity.
  refine ⟨fun i => ((row_lift_killing_potential_affine n t y h v x).1 i).1,
    fun z => (row_lift_killing_factor_le_one n t (y + z • h) v).1, ?_, hsecond⟩
  have heq : (fun z : ℝ => ∫ r : ℝ in 0..(t : ℝ), ∑ i : Fin n,
      Real.exp (((y + z • h) i.succ + v i.succ r.toNNReal) -
        ((y + z • h) i.castSucc + v i.castSucc r.toNNReal))) =
      (fun z : ℝ => ∑ i : Fin n, w i * Real.exp (z * d i)) := by
    funext z
    exact (row_lift_killing_potential_affine n t y h v z).2.2
  rw [heq]
  exact hfirst


/-- The gap-sum derivatives of the potential in `row_lift_killing_factor_le_one`
and `row_lift_density_continuous` are bounded by the potential itself. -/
theorem row_lift_killing_potential_derivative_bounds (n : ℕ) (t : ℝ≥0)
    (y h : TodaState n) (v : InputPaths n) (x : ℝ) :
    let w := fun i : Fin n => ∫ r : ℝ in 0..(t : ℝ),
      Real.exp ((y i.succ + v i.succ r.toNNReal) -
        (y i.castSucc + v i.castSucc r.toNNReal))
    let d := fun i : Fin n => h i.succ - h i.castSucc
    let A := ∫ r : ℝ in 0..(t : ℝ), ∑ i : Fin n,
      Real.exp (((y + x • h) i.succ + v i.succ r.toNNReal) -
        ((y + x • h) i.castSucc + v i.castSucc r.toNNReal))
    (∀ i : Fin n, IntervalIntegrable (fun r : ℝ =>
      Real.exp ((y i.succ + v i.succ r.toNNReal) -
        (y i.castSucc + v i.castSucc r.toNNReal))) volume 0 (t : ℝ)) ∧
    (∀ z : ℝ, IntervalIntegrable (fun r : ℝ => ∑ i : Fin n,
      Real.exp (((y + z • h) i.succ + v i.succ r.toNNReal) -
        ((y + z • h) i.castSucc + v i.castSucc r.toNNReal))) volume 0 (t : ℝ)) ∧
    |∑ i : Fin n, w i * Real.exp (x * d i) * d i| ≤ 2 * ‖h‖ * A ∧
    |∑ i : Fin n, w i * Real.exp (x * d i) * (d i)^2| ≤ 4 * ‖h‖^2 * A := by
  intro w d A
  refine ⟨fun i => ((row_lift_killing_potential_affine n t y h v x).1 i).1,
    fun z => (row_lift_killing_factor_le_one n t (y + z • h) v).1, ?_⟩
  -- The shifted gap weights are nonnegative and sum to the literal potential.
  let q : Fin n → ℝ := fun i => w i * Real.exp (x * d i)
  have hq (i : Fin n) : 0 ≤ q i :=
    mul_nonneg ((row_lift_killing_potential_affine n t y h v x).1 i).2
      (Real.exp_nonneg _)
  have hA : A = ∑ i : Fin n, q i :=
    (row_lift_killing_potential_affine n t y h v x).2.2
  have hd (i : Fin n) : |d i| ≤ 2 * ‖h‖ := row_lift_killing_direction_gap_bound n h i
  have hd2 (i : Fin n) : (d i)^2 ≤ 4 * ‖h‖^2 := by
    have hs := sq_le_sq₀ (abs_nonneg (d i)) (by positivity : 0 ≤ 2 * ‖h‖)
    have ht := hs.mpr (hd i)
    rw [sq_abs] at ht
    nlinarith only [ht]
  -- Apply the triangle inequality and the coordinate gap bound termwise.
  constructor
  · calc
      |∑ i : Fin n, q i * d i| ≤ ∑ i : Fin n, |q i * d i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin n, q i * (2 * ‖h‖) := by
        apply Finset.sum_le_sum
        intro i _
        rw [abs_mul, abs_of_nonneg (hq i)]
        exact mul_le_mul_of_nonneg_left (hd i) (hq i)
      _ = 2 * ‖h‖ * A := by rw [hA, Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
  · calc
      |∑ i : Fin n, q i * (d i)^2| ≤ ∑ i : Fin n, |q i * (d i)^2| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin n, q i * (4 * ‖h‖^2) := by
        apply Finset.sum_le_sum
        intro i _
        rw [abs_of_nonneg (mul_nonneg (hq i) (sq_nonneg _))]
        exact mul_le_mul_of_nonneg_left (hd2 i) (hq i)
      _ = 4 * ‖h‖^2 * A := by rw [hA, Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring


private theorem potential_exp_bounds (a : ℝ) (ha : 0 ≤ a) :
    a * Real.exp (-a) ≤ 1 ∧ a^2 * Real.exp (-a) ≤ 4 := by
  -- The tangent-line estimate for exp at zero bounds the linear term.
  have he : a ≤ Real.exp a := by linarith [Real.add_one_le_exp a]
  have hp : 0 ≤ Real.exp (-a) := Real.exp_nonneg _
  have hid : Real.exp a * Real.exp (-a) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  refine ⟨?_, ?_⟩
  · calc
      a * Real.exp (-a) ≤ Real.exp a * Real.exp (-a) := mul_le_mul_of_nonneg_right he hp
      _ = 1 := hid
  -- Apply the same estimate at half the argument, then square.
  · have hh : a / 2 ≤ Real.exp (a / 2) := by linarith [Real.add_one_le_exp (a / 2)]
    have hs : (a / 2)^2 ≤ (Real.exp (a / 2))^2 :=
      (sq_le_sq₀ (by positivity) (Real.exp_nonneg _)).2 hh
    have hexp : (Real.exp (a / 2))^2 = Real.exp a := by
      rw [pow_two, ← Real.exp_add]
      congr 1
      ring
    rw [hexp] at hs
    have hm := mul_le_mul_of_nonneg_right hs hp
    nlinarith only [hm, hid]


/-- The actual killing factor from `row_lift_killing_factor_le_one` and
`row_lift_density_continuous` has the displayed first and second directional
derivatives, bounded uniformly over all driving paths. -/
theorem hasDerivAt_row_lift_killing_factor_bounds (n : ℕ) (t : ℝ≥0)
    (y h : TodaState n) (v : InputPaths n) (x : ℝ) :
    let w := fun i : Fin n => ∫ r : ℝ in 0..(t : ℝ),
      Real.exp ((y i.succ + v i.succ r.toNNReal) -
        (y i.castSucc + v i.castSucc r.toNNReal))
    let d := fun i : Fin n => h i.succ - h i.castSucc
    let A := fun z : ℝ => ∫ r : ℝ in 0..(t : ℝ), ∑ i : Fin n,
      Real.exp (((y + z • h) i.succ + v i.succ r.toNNReal) -
        ((y + z • h) i.castSucc + v i.castSucc r.toNNReal))
    let D := fun z : ℝ => ∑ i : Fin n, w i * Real.exp (z * d i) * d i
    let E := fun z : ℝ => ∑ i : Fin n, w i * Real.exp (z * d i) * (d i)^2
    (∀ i : Fin n, IntervalIntegrable (fun r : ℝ =>
      Real.exp ((y i.succ + v i.succ r.toNNReal) -
        (y i.castSucc + v i.castSucc r.toNNReal))) volume 0 (t : ℝ)) ∧
    (∀ z : ℝ, IntervalIntegrable (fun r : ℝ => ∑ i : Fin n,
      Real.exp (((y + z • h) i.succ + v i.succ r.toNNReal) -
        ((y + z • h) i.castSucc + v i.castSucc r.toNNReal))) volume 0 (t : ℝ)) ∧
    HasDerivAt (fun z => Real.exp (-(A z))) (-Real.exp (-(A x)) * D x) x ∧
    HasDerivAt (fun z => -Real.exp (-(A z)) * D z)
      (Real.exp (-(A x)) * ((D x)^2 - E x)) x ∧
    |-Real.exp (-(A x)) * D x| ≤ 2 * ‖h‖ ∧
    |Real.exp (-(A x)) * ((D x)^2 - E x)| ≤ 20 * ‖h‖^2 := by
  intro w d A D E
  -- Differentiate the literal potential and its first derivative.
  have hA (z : ℝ) : HasDerivAt A (D z) z :=
    (hasDerivAt_row_lift_killing_potential n t y h v z).2.2.1
  have hD (z : ℝ) : HasDerivAt D (E z) z :=
    (hasDerivAt_row_lift_killing_potential n t y h v z).2.2.2
  have hk : HasDerivAt (fun z => Real.exp (-(A z))) (-Real.exp (-(A x)) * D x) x := by
    convert (hA x).neg.exp using 1; simp only [Pi.neg_apply]; ring
  have hk' : HasDerivAt (fun z => -Real.exp (-(A z)) * D z)
      (Real.exp (-(A x)) * ((D x)^2 - E x)) x := by
    convert hk.neg.mul (hD x) using 1; simp only [Pi.neg_apply]; ring
  -- The potential is nonnegative, and its derivatives are bounded by it.
  have ha : 0 ≤ A x := (row_lift_killing_direction_integrable n t (y + x • h) h v).2.2.2
  have hb : |D x| ≤ 2 * ‖h‖ * A x ∧ |E x| ≤ 4 * ‖h‖^2 * A x :=
    (row_lift_killing_potential_derivative_bounds n t y h v x).2.2
  have hp : 0 ≤ Real.exp (-(A x)) := Real.exp_nonneg _
  have he := potential_exp_bounds (A x) ha
  refine ⟨fun i => ((row_lift_killing_potential_affine n t y h v x).1 i).1,
    fun z => (row_lift_killing_factor_le_one n t (y + z • h) v).1, hk, hk', ?_, ?_⟩
  · -- The first derivative is bounded by the first scalar exponential estimate.
    rw [abs_mul, abs_neg, abs_of_nonneg hp]
    calc
      Real.exp (-(A x)) * |D x| ≤ Real.exp (-(A x)) * (2 * ‖h‖ * A x) :=
        mul_le_mul_of_nonneg_left hb.1 hp
      _ = (2 * ‖h‖) * (A x * Real.exp (-(A x))) := by ring
      _ ≤ 2 * ‖h‖ * 1 := mul_le_mul_of_nonneg_left he.1 (by positivity)
      _ = _ := mul_one _
  · -- Bound the square and the second derivative separately before using decay.
    have hd2 : (D x)^2 ≤ (2 * ‖h‖ * A x)^2 := by
      have hh := (sq_le_sq₀ (abs_nonneg (D x)) (by positivity : 0 ≤ 2 * ‖h‖ * A x)).2 hb.1
      simpa only [sq_abs] using hh
    have hc : |(D x)^2 - E x| ≤ (2 * ‖h‖ * A x)^2 + 4 * ‖h‖^2 * A x := by
      calc
        |(D x)^2 - E x| ≤ |(D x)^2| + |E x| := abs_sub _ _
        _ ≤ (2 * ‖h‖ * A x)^2 + 4 * ‖h‖^2 * A x := by
          rw [abs_of_nonneg (sq_nonneg _)]
          exact add_le_add hd2 hb.2
    rw [abs_mul, abs_of_nonneg hp]
    calc
      Real.exp (-(A x)) * |(D x)^2 - E x| ≤
          Real.exp (-(A x)) * ((2 * ‖h‖ * A x)^2 + 4 * ‖h‖^2 * A x) :=
        mul_le_mul_of_nonneg_left hc hp
      _ = 4 * ‖h‖^2 * ((A x)^2 * Real.exp (-(A x)) +
            A x * Real.exp (-(A x))) := by ring
      _ ≤ 4 * ‖h‖^2 * (4 + 1) :=
        mul_le_mul_of_nonneg_left (add_le_add he.2 he.1) (by positivity)
      _ = 20 * ‖h‖^2 := by ring

end PathLaws.Polymer.OCY
