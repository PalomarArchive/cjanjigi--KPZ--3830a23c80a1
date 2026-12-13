module

public import GaussianAnalysis.Mollifier.RealBase
public import PathLaws.Queues.BasicAux

@[expose] public section

/-! # Smooth calibration cusps

Deterministic mollification for `SHE`, `lm:stat`, lane B repair item 2.
-/

noncomputable section

open Set MeasureTheory
open scoped Convolution

namespace KPZErgodicity.StationaryMean

private theorem radius_bound (ρ : GaussianAnalysis.RealMollifier) {y : ℝ}
    (hy : ρ.toFun y ≠ 0) : |y| ≤ ρ.radius := by
  exact abs_le.mpr (ρ.support_subset (subset_tsupport _ hy))

private theorem kernel_bounds (a : ℝ) (ha : 0 < a)
    (ρ : GaussianAnalysis.RealMollifier) (x y : ℝ) (hy : ρ.toFun y ≠ 0) :
    Real.exp (-a * ρ.radius) * Real.exp (-a * |x|) ≤ Real.exp (-a * |x - y|) ∧
      Real.exp (-a * |x - y|) ≤ Real.exp (a * ρ.radius) * Real.exp (-a * |x|) := by
  have hyr := radius_bound ρ hy
  have hxy : |x - y| ≤ |x| + |y| := abs_sub x y
  have hx : |x| ≤ |x - y| + |y| := by
    simpa only [sub_add_cancel] using abs_add_le (x - y) y
  rw [← Real.exp_add, ← Real.exp_add]
  constructor <;> apply Real.exp_le_exp.mpr <;> nlinarith only [ha, hyr, hxy, hx]

private theorem cusp_deriv (a : ℝ) (ρ : GaussianAnalysis.RealMollifier)
    (hi : ∀ x, Integrable (fun y => ρ.toFun y * Real.exp (-a * |x - y|))) :
    ∀ x, deriv (deriv (fun x => ∫ y, ρ.toFun y * Real.exp (-a * |x - y|))) x =
      a ^ 2 * (∫ y, ρ.toFun y * Real.exp (-a * |x - y|)) - 2 * a * ρ.toFun x := by
  -- The two weighted densities are continuous and compactly supported.
  let f : ℝ → ℝ := fun y => Real.exp (a * y) * ρ.toFun y
  let g : ℝ → ℝ := fun y => Real.exp (-a * y) * ρ.toFun y
  have hf : Continuous f := (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
    ρ.smooth.continuous
  have hg : Continuous g := (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
    ρ.smooth.continuous
  have hfi : Integrable f := hf.integrable_of_hasCompactSupport ρ.compactSupport.mul_left
  have hgi : Integrable g := hg.integrable_of_hasCompactSupport ρ.compactSupport.mul_left
  let L : ℝ → ℝ := fun x => Real.exp (-a * x) * ∫ y in Iic x, f y
  let R : ℝ → ℝ := fun x => Real.exp (a * x) * ∫ y in Ioi x, g y
  -- Split at x, assigning the endpoint to the left half-line.
  have hsplit (x : ℝ) : (∫ y, ρ.toFun y * Real.exp (-a * |x - y|)) = L x + R x := by
    rw [← intervalIntegral.integral_Iic_add_Ioi (hi x).integrableOn (hi x).integrableOn]
    congr 1
    · dsimp [L]
      rw [← integral_const_mul]
      apply setIntegral_congr_fun measurableSet_Iic
      intro y hy
      dsimp [f]
      rw [abs_of_nonneg (sub_nonneg.mpr hy), ← mul_assoc, ← Real.exp_add]
      rw [show -a * (x - y) = -a * x + a * y by ring]
      exact mul_comm _ _
    · dsimp [R]
      rw [← integral_const_mul]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro y hy
      dsimp [g]
      rw [abs_of_neg (sub_neg.mpr hy), ← mul_assoc, ← Real.exp_add]
      rw [show -a * (-(x - y)) = a * x + -a * y by ring]
      exact mul_comm _ _
  -- The right primitive is total mass minus the left primitive.
  have hright : (fun x => ∫ y in Ioi x, g y) =
      fun x => (∫ y, g y) - ∫ y in Iic x, g y := by
    funext x
    have h := intervalIntegral.integral_Iic_add_Ioi hgi.integrableOn hgi.integrableOn (b := x)
    linarith only [h]
  have hcancel (x : ℝ) : Real.exp (-a * x) * Real.exp (a * x) = 1 := by
    rw [← Real.exp_add]
    rw [show -a * x + a * x = 0 by ring, Real.exp_zero]
  -- Product differentiation gives L' = -a L + ρ and R' = a R - ρ.
  have hL (x : ℝ) : HasDerivAt L (-a * L x + ρ.toFun x) x := by
    have hd := ((hasDerivAt_id x).const_mul (-a)).exp.mul
      (PathLaws.Queues.hasDerivAt_integral_Iic hf (fun _ => hfi.integrableOn) x)
    simp only [id_eq, mul_one] at hd
    convert hd using 1
    dsimp [L, f]
    calc
      -a * (Real.exp (-a * x) * ∫ y in Iic x, Real.exp (a * y) * ρ.toFun y) + ρ.toFun x =
          Real.exp (-a * x) * (-a) * (∫ y in Iic x, Real.exp (a * y) * ρ.toFun y) +
            (Real.exp (-a * x) * Real.exp (a * x)) * ρ.toFun x := by rw [hcancel]; ring
      _ = _ := by ring
  have hR (x : ℝ) : HasDerivAt R (a * R x - ρ.toFun x) x := by
    have hp : HasDerivAt (fun x => ∫ y in Ioi x, g y) (-g x) x := by
      rw [hright]
      exact (PathLaws.Queues.hasDerivAt_integral_Iic hg (fun _ => hgi.integrableOn) x).const_sub _
    have hd := ((hasDerivAt_id x).const_mul a).exp.mul hp
    simp only [id_eq, mul_one] at hd
    convert hd using 1
    dsimp [R, g]
    have hc : Real.exp (a * x) * Real.exp (-a * x) = 1 := by
      rw [mul_comm]; exact hcancel x
    calc
      a * (Real.exp (a * x) * ∫ y in Ioi x, Real.exp (-a * y) * ρ.toFun y) - ρ.toFun x =
          Real.exp (a * x) * a * (∫ y in Ioi x, Real.exp (-a * y) * ρ.toFun y) -
            (Real.exp (a * x) * Real.exp (-a * x)) * ρ.toFun x := by rw [hc]; ring
      _ = _ := by ring
  -- Identify the first derivative as a function, then differentiate that equality.
  have hfirst : deriv (fun x => ∫ y, ρ.toFun y * Real.exp (-a * |x - y|)) =
      fun x => a * (R x - L x) := by
    funext x
    have hd := (hL x).add (hR x)
    change HasDerivAt (fun x => L x + R x) _ x at hd
    have heq : (fun x => ∫ y, ρ.toFun y * Real.exp (-a * |x - y|)) = fun x => L x + R x :=
      funext hsplit
    rw [heq, hd.deriv]
    ring
  intro x
  rw [hfirst]
  have hd := ((hR x).sub (hL x)).const_mul a
  simp only [Pi.sub_apply] at hd
  rw [hd.deriv, hsplit]
  ring

/-- The convolution calibration cusp is positive, twice continuously differentiable,
with exponential bounds and its explicit second derivative; `SHE`, `lm:stat`,
lane B repair item 2. -/
theorem exists_smooth_calibration_cusp (a : ℝ) (ha : 0 < a)
    (ρ : GaussianAnalysis.RealMollifier) :
    ∃ φ : C(ℝ, ℝ),
      (∀ x, Integrable (fun y => ρ.toFun y * Real.exp (-a * |x - y|))) ∧
      (∀ x, φ x = ∫ y, ρ.toFun y * Real.exp (-a * |x - y|)) ∧
      ContDiff ℝ 2 (φ : ℝ → ℝ) ∧
      (∀ x, Real.exp (-a * ρ.radius) * Real.exp (-a * |x|) ≤ φ x) ∧
      (∀ x, φ x ≤ Real.exp (a * ρ.radius) * Real.exp (-a * |x|)) ∧
      (∀ x, deriv (deriv (φ : ℝ → ℝ)) x = a ^ 2 * φ x - 2 * a * ρ.toFun x) ∧
      (∀ x, 0 < φ x) ∧
      ∃ A : ℝ, 0 < A ∧
        (∀ x, |φ x| ≤ A * Real.exp (-a * |x|)) ∧
        (∀ x, |deriv (deriv (φ : ℝ → ℝ)) x| ≤ A * Real.exp (-a * |x|)) := by
  -- Compact support and local integrability supply convolution existence and smoothness.
  have hk : Continuous (fun x : ℝ => Real.exp (-a * |x|)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_abs)
  have hi (x : ℝ) : Integrable (fun y => ρ.toFun y * Real.exp (-a * |x - y|)) :=
    ρ.compactSupport.convolutionExists_left (ContinuousLinearMap.mul ℝ ℝ)
      ρ.smooth.continuous hk.locallyIntegrable x
  have hs : ContDiff ℝ 2 (fun x => ∫ y, ρ.toFun y * Real.exp (-a * |x - y|)) :=
    ρ.compactSupport.contDiff_convolution_left (ContinuousLinearMap.mul ℝ ℝ)
      (ρ.smooth.of_le (by norm_num)) hk.locallyIntegrable
  let φ : C(ℝ, ℝ) := ⟨(fun x => ∫ y, ρ.toFun y * Real.exp (-a * |x - y|)), hs.continuous⟩
  -- Compare the integrands on the support; outside it all three vanish.
  have hlo (x : ℝ) : Real.exp (-a * ρ.radius) * Real.exp (-a * |x|) ≤ φ x := by
    have hm := integral_mono (ρ.integrable.mul_const
      (Real.exp (-a * ρ.radius) * Real.exp (-a * |x|))) (hi x) (fun y => ?_)
    · change _ ≤ ∫ y, ρ.toFun y * Real.exp (-a * |x - y|)
      simpa only [integral_mul_const, ρ.integral_eq_one, one_mul] using hm
    · by_cases hy : ρ.toFun y = 0
      · simp only [hy, zero_mul, le_refl]
      · exact mul_le_mul_of_nonneg_left (kernel_bounds a ha ρ x y hy).1 (ρ.nonneg y)
  have hup (x : ℝ) : φ x ≤ Real.exp (a * ρ.radius) * Real.exp (-a * |x|) := by
    have hm := integral_mono (hi x) (ρ.integrable.mul_const
      (Real.exp (a * ρ.radius) * Real.exp (-a * |x|))) (fun y => ?_)
    · change (∫ y, ρ.toFun y * Real.exp (-a * |x - y|)) ≤ _
      simpa only [integral_mul_const, ρ.integral_eq_one, one_mul] using hm
    · by_cases hy : ρ.toFun y = 0
      · simp only [hy, zero_mul, le_refl]
      · exact mul_le_mul_of_nonneg_left (kernel_bounds a ha ρ x y hy).2 (ρ.nonneg y)
  have hpos (x : ℝ) : 0 < φ x :=
    lt_of_lt_of_le (mul_pos (Real.exp_pos _) (Real.exp_pos _)) (hlo x)
  have hderiv (x : ℝ) : deriv (deriv (φ : ℝ → ℝ)) x =
      a ^ 2 * φ x - 2 * a * ρ.toFun x := cusp_deriv a ρ hi x
  refine ⟨φ, hi, fun _ => rfl, hs, hlo, hup, hderiv, hpos, ?_⟩
  -- A finite bound for the mollifier becomes an exponential bound on its support.
  obtain ⟨M₀, hM₀⟩ := ρ.compactSupport.exists_bound_of_continuous ρ.smooth.continuous
  let M : ℝ := |M₀| + 1
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hbound (x : ℝ) : |ρ.toFun x| ≤ M :=
    (hM₀ x).trans (by dsimp [M]; exact (le_abs_self M₀).trans (le_add_of_nonneg_right zero_le_one))
  let E := Real.exp (a * ρ.radius)
  have hE : 0 < E := Real.exp_pos _
  have hρ (x : ℝ) : |ρ.toFun x| ≤ M * E * Real.exp (-a * |x|) := by
    by_cases hx : ρ.toFun x = 0
    · rw [hx, abs_zero]
      exact mul_nonneg (mul_nonneg hM hE.le) (Real.exp_pos _).le
    · have hw : 1 ≤ E * Real.exp (-a * |x|) := by
        dsimp [E]
        rw [← Real.exp_add]
        apply Real.one_le_exp_iff.mpr
        nlinarith only [ha, radius_bound ρ hx]
      calc
        |ρ.toFun x| ≤ M := hbound x
        _ ≤ M * (E * Real.exp (-a * |x|)) := by
          simpa only [mul_one] using mul_le_mul_of_nonneg_left hw hM
        _ = _ := by ring
  -- The comparison and cusp identity give one common positive envelope.
  let A := E + (a ^ 2 * E + 2 * a * M * E)
  have hA : 0 < A := by dsimp [A]; positivity
  have hEA : E ≤ A := le_add_of_nonneg_right (by positivity)
  have hDA : a ^ 2 * E + 2 * a * M * E ≤ A := le_add_of_nonneg_left hE.le
  refine ⟨A, hA, ?_, ?_⟩
  · intro x
    rw [abs_of_pos (hpos x)]
    exact (hup x).trans (mul_le_mul_of_nonneg_right hEA (Real.exp_pos _).le)
  · intro x
    rw [hderiv]
    calc
      |a ^ 2 * φ x - 2 * a * ρ.toFun x| ≤ |a ^ 2 * φ x| + |2 * a * ρ.toFun x| := abs_sub _ _
      _ = a ^ 2 * φ x + 2 * a * |ρ.toFun x| := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg a),
          abs_of_pos (hpos x), abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos ha]
      _ ≤ a ^ 2 * (E * Real.exp (-a * |x|)) +
          2 * a * (M * E * Real.exp (-a * |x|)) :=
        add_le_add (mul_le_mul_of_nonneg_left (hup x) (sq_nonneg a))
          (mul_le_mul_of_nonneg_left (hρ x) (by positivity))
      _ = (a ^ 2 * E + 2 * a * M * E) * Real.exp (-a * |x|) := by ring
      _ ≤ A * Real.exp (-a * |x|) := mul_le_mul_of_nonneg_right hDA (Real.exp_pos _).le

end KPZErgodicity.StationaryMean
