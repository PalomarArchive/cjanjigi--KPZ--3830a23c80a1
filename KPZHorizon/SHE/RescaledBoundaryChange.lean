module

public import KPZHorizon.SHE.InvariancePrefactor
public import KPZHorizon.OCY.ScalingPrefactor
public import KPZHorizon.Frozen.SHE.HorizonInvariant.IsRescaledSdBoundary
public import KPZHorizon.Frozen.SHE.HorizonInvariant.SheInvarRescaledProjection
public import KPZHorizon.Frozen.SHE.HorizonInvariant.IsNormalizedScaledOcyBoundary
public import PathLaws.Polymer.SemiDiscrete.Kernel
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! The finite integral change of variables following H `872`, with KH-E53. -/

@[expose] public section

open MeasureTheory PathLaws.Queues PathLaws.Polymer.SemiDiscrete

namespace KPZHorizon

/-- H `872`: dilation by the square root maps the moving half-line to the
original semi-discrete integration half-line, keeping its real spatial center. -/
theorem sheInvar_dilation_le (N : ℕ+) (t x y : ℝ) :
    x ≤ t * Real.sqrt (N : ℝ) + y ↔
      Real.sqrt (N : ℝ) * x ≤ ocyBrownianCoordinate N t y := by
  have hs : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr N.pos)
  have he : Real.sqrt (N : ℝ) * (t * Real.sqrt (N : ℝ) + y) =
      ocyBrownianCoordinate N t y := by
    unfold ocyBrownianCoordinate
    calc
      _ = t * (Real.sqrt (N : ℝ)) ^ 2 + y * Real.sqrt (N : ℝ) := by ring
      _ = _ := by rw [Real.sq_sqrt (Nat.cast_nonneg N.val)]
  rw [← he, mul_le_mul_iff_right₀ hs]

/-- H `872`: the centered datum times the full scaled kernel is the dilated
semi-discrete integrand times its exact exponential and Jacobian factors. -/
theorem sheInvar_scaled_integrand (B : Environment) (β : PositiveTemperature)
    (N : ℕ+) (t : ℝ) (ht : 0 < t) {k : ℕ} (lam : Fin k → ℝ)
    (H : HorizonPath) (i : Fin k) (y x : ℝ)
    (hn : 0 ≤ ⌊t * (N : ℝ)⌋) (hx : x ≤ t * Real.sqrt (N : ℝ) + y) :
    sheInvarRescaledProjection β N lam H x i *
        scaledOcyKernel B (sheInvarTemperature β N) N ⟨(0, x, t, y), ht⟩ =
      (Real.sqrt (N : ℝ) * Real.exp
        (-((N : ℝ) + β.1 ^ 2 * Real.sqrt (N : ℝ) / 2) * t -
          sheInvarCenter β N * y)) *
        (expProfile (sheInvarTemperature β N) (H.1 (sheInvarDrift β N (lam i)))
          (Real.sqrt (N : ℝ) * x) *
          (zSd B (sheInvarTemperature β N) ⟨(0, ⌊t * (N : ℝ)⌋), hn⟩
            ⟨(Real.sqrt (N : ℝ) * x, ocyBrownianCoordinate N t y),
              (sheInvar_dilation_le N t x y).mp hx⟩).1) := by
  have ho : ocyBrownianCoordinate N 0 x ≤ ocyBrownianCoordinate N t y := by
    simpa only [ocyBrownianCoordinate, zero_mul, zero_add, mul_comm] using
      (sheInvar_dilation_le N t x y).mp hx
  -- Reuse the ordinary OCY normalization and its invariant-temperature specialization.
  have hk := scaled_ocy_kernel_eq_prefactor_identity B (sheInvarTemperature β N)
    N ⟨(0, x, t, y), ht⟩ ho
  have hl : (⟨(⌊(0 : ℝ) * (N : ℝ)⌋, ⌊t * (N : ℝ)⌋),
      Int.floor_le_floor (mul_le_mul_of_nonneg_right ht.le (Nat.cast_nonneg N.val))⟩ :
        LevelInterval) = ⟨(0, ⌊t * (N : ℝ)⌋), hn⟩ := by
    apply Subtype.ext
    exact Prod.ext (by norm_num) rfl
  have hep : (⟨(ocyBrownianCoordinate N 0 x, ocyBrownianCoordinate N t y), ho⟩ :
      OrderedEndpoints) = ⟨(Real.sqrt (N : ℝ) * x, ocyBrownianCoordinate N t y),
        (sheInvar_dilation_le N t x y).mp hx⟩ := by
    apply Subtype.ext
    exact Prod.ext (by dsimp [ocyBrownianCoordinate]; ring) rfl
  rw [hl, hep] at hk
  rw [hk, she_invar_scaling_prefactor_impl]
  let z := (zSd B (sheInvarTemperature β N) ⟨(0, ⌊t * (N : ℝ)⌋), hn⟩
    ⟨(Real.sqrt (N : ℝ) * x, ocyBrownianCoordinate N t y),
      (sheInvar_dilation_le N t x y).mp hx⟩).1
  change Real.exp ((sheInvarTemperature β N).1 *
    H.1 (sheInvarDrift β N (lam i)) (x * Real.sqrt (N : ℝ)) -
      sheInvarCenter β N * x) *
    (Real.sqrt (N : ℝ) * Real.exp
      (-((N : ℝ) + β.1 ^ 2 * Real.sqrt (N : ℝ) / 2) * t -
        sheInvarCenter β N * (y - x)) * z) =
      (Real.sqrt (N : ℝ) * Real.exp
        (-((N : ℝ) + β.1 ^ 2 * Real.sqrt (N : ℝ) / 2) * t -
          sheInvarCenter β N * y)) *
        (Real.exp ((sheInvarTemperature β N).1 *
          H.1 (sheInvarDrift β N (lam i)) (Real.sqrt (N : ℝ) * x)) * z)
  rw [mul_comm x (Real.sqrt _)]
  -- The x-dependent centering cancels inside the exponential.
  have he (p c d : ℝ) : Real.exp (p - c * x) * Real.exp (d - c * (y - x)) =
      Real.exp (d - c * y) * Real.exp p := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  calc
    _ = Real.sqrt (N : ℝ) *
        (Real.exp ((sheInvarTemperature β N).1 *
          H.1 (sheInvarDrift β N (lam i)) (Real.sqrt (N : ℝ) * x) -
            sheInvarCenter β N * x) *
          Real.exp (-((N : ℝ) + β.1 ^ 2 * Real.sqrt (N : ℝ) / 2) * t -
            sheInvarCenter β N * (y - x))) * z := by ring
    _ = _ := by rw [he]; ring

/-- H `872`, change of variables: both finiteness and the literal value of the
scaled boundary integral follow by dilation on its exact moving half-line. -/
theorem sheInvar_scaled_boundary_value (B : Environment) (β : PositiveTemperature)
    (N : ℕ+) (t : ℝ) (ht : 0 < t) {k : ℕ} (lam : Fin k → ℝ)
    (H : HorizonPath) (i : Fin k) (y : ℝ) (hn : 0 ≤ ⌊t * (N : ℝ)⌋)
    (h : boundary_domain B (sheInvarTemperature β N) ⌊t * (N : ℝ)⌋
      (expProfile (sheInvarTemperature β N) (H.1 (sheInvarDrift β N (lam i))))
      (ocyBrownianCoordinate N t y)) :
    scaled_ocy_boundary_value B (sheInvarTemperature β N) N t y ht
      (fun x => sheInvarRescaledProjection β N lam H x i)
      (Real.exp (-((N : ℝ) + β.1 ^ 2 * Real.sqrt (N : ℝ) / 2) * t -
        sheInvarCenter β N * y) *
        (zBoundary B (sheInvarTemperature β N) ⌊t * (N : ℝ)⌋
          (expProfile (sheInvarTemperature β N) (H.1 (sheInvarDrift β N (lam i))))
          (ocyBrownianCoordinate N t y) h).1) := by
  classical
  let s := Real.sqrt (N : ℝ)
  let b := t * s + y
  let f := expProfile (sheInvarTemperature β N) (H.1 (sheInvarDrift β N (lam i)))
  let G : ℝ → ℝ := fun x => if hx : x ≤ ocyBrownianCoordinate N t y then
    f x * (zSd B (sheInvarTemperature β N) ⟨(0, ⌊t * (N : ℝ)⌋), hn⟩
      ⟨(x, ocyBrownianCoordinate N t y), hx⟩).1 else 0
  let F : ℝ → ℝ := fun x => sheInvarRescaledProjection β N lam H x i *
    scaledOcyKernel B (sheInvarTemperature β N) N ⟨(0, x, t, y), ht⟩
  let c := Real.exp (-((N : ℝ) + β.1 ^ 2 * s / 2) * t - sheInvarCenter β N * y)
  have hs : 0 < s := Real.sqrt_pos.mpr (Nat.cast_pos.mpr N.pos)
  obtain ⟨hG, hzG⟩ := zBoundary_guarded_spec B (sheInvarTemperature β N)
    ⌊t * (N : ℝ)⌋ hn f (ocyBrownianCoordinate N t y) h
  change Integrable G at hG
  change (zBoundary B (sheInvarTemperature β N) ⌊t * (N : ℝ)⌋ f
    (ocyBrownianCoordinate N t y) h).1 = ∫ x, G x at hzG
  -- Guarding the half-line permits the same real dilation for integrability and value.
  have hguard : (Set.Iic b).indicator F = fun x => (s * c) * G (s * x) := by
    funext x
    by_cases hx : x ≤ b
    · have ho : s * x ≤ ocyBrownianCoordinate N t y :=
        (sheInvar_dilation_le N t x y).mp hx
      rw [Set.indicator_of_mem (show x ∈ Set.Iic b from hx)]
      simp only [G, dite_eq_left ho]
      exact sheInvar_scaled_integrand B β N t ht lam H i y x hn hx
    · have ho : ¬s * x ≤ ocyBrownianCoordinate N t y :=
        fun ho => hx ((sheInvar_dilation_le N t x y).mpr ho)
      rw [Set.indicator_of_notMem (show x ∉ Set.Iic b from hx)]
      simp only [G, dite_eq_right ho, mul_zero]
  have hF : IntegrableOn F (Set.Iic b) := by
    rw [← integrable_indicator_iff measurableSet_Iic, hguard]
    exact (hG.comp_mul_left' hs.ne').const_mul _
  refine ⟨hF, ?_⟩
  change c * (zBoundary B (sheInvarTemperature β N) ⌊t * (N : ℝ)⌋ f
    (ocyBrownianCoordinate N t y) h).1 = ∫ x in Set.Iic b, F x
  -- The Jacobian s⁻¹ cancels the s in the complete kernel prefactor.
  rw [← integral_indicator measurableSet_Iic, hguard, integral_const_mul,
    Measure.integral_comp_mul_left, abs_of_pos (inv_pos.mpr hs), smul_eq_mul]
  change c * _ = s * c * (s⁻¹ * ∫ x, G x)
  rw [hzG]
  field_simp

/-- H `872`, KH-E53: the rescaled normalized semi-discrete path satisfies
the scaled OCY integral relation with its strictly positive literal denominator. -/
theorem rescaled_sd_boundary_is_normalized_scaled_ocy_boundary
    (B : Environment) (β : PositiveTemperature) (N : ℕ+) (t : ℝ) (ht : 0 < t)
    {k : ℕ} (lam : Fin k → ℝ) (H : HorizonPath) (U : C(ℝ, Fin k → ℝ))
    (hlevel : 0 ≤ ⌊t * (N : ℝ)⌋)
    (hU : is_rescaled_sd_boundary B β N t lam H U) :
    is_normalized_scaled_ocy_boundary B (sheInvarTemperature β N) N t ht
      (sheInvarRescaledProjection β N lam H) U := by
  classical
  obtain ⟨Q, hQ, hpos, hUQ⟩ := hU
  choose d hD hQval using hQ
  let D (i : Fin k) := (zBoundary B (sheInvarTemperature β N) ⌊t * (N : ℝ)⌋
    (expProfile (sheInvarTemperature β N) (H.1 (sheInvarDrift β N (lam i))))
    0 (d i 0)).1
  let c := Real.exp (-((N : ℝ) + β.1 ^ 2 * Real.sqrt (N : ℝ) / 2) * t)
  let A : C(ℝ, Fin k → ℝ) := ⟨fun y i =>
    c * Real.exp (-(sheInvarCenter β N * y)) * D i *
      Q (ocyBrownianCoordinate N t y) i, continuous_pi fun i => by
        exact ((continuous_const.mul
          (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg)).mul
            continuous_const).mul ((continuous_apply i).comp
              (Q.continuous.comp (continuous_const.add
                (continuous_id.mul continuous_const))))⟩
  have hc : 0 < c := Real.exp_pos _
  have hDi (i : Fin k) : 0 < D i := hD i
  refine ⟨A, ?_, ?_, ?_⟩
  · intro i y
    have hv := sheInvar_scaled_boundary_value B β N t ht lam H i y hlevel
      (d i (ocyBrownianCoordinate N t y))
    have hq := hQval i (ocyBrownianCoordinate N t y)
    change Q (ocyBrownianCoordinate N t y) i = _ / D i at hq
    convert hv using 1
    change c * Real.exp (-(sheInvarCenter β N * y)) * D i *
      Q (ocyBrownianCoordinate N t y) i = _
    rw [hq, Real.exp_sub, div_eq_mul_inv, Real.exp_neg]
    dsimp [c]
    field_simp [ne_of_gt (hDi i)]
  · intro i
    change 0 < c * Real.exp (-(sheInvarCenter β N * 0)) * D i *
      Q (ocyBrownianCoordinate N t 0) i
    simp only [mul_zero, neg_zero, Real.exp_zero, mul_one,
      ocyBrownianCoordinate, zero_mul, add_zero]
    exact mul_pos (mul_pos hc (hDi i)) (hpos i)
  · intro y i
    rw [hUQ]
    change _ = (c * Real.exp (-(sheInvarCenter β N * y)) * D i *
      Q (ocyBrownianCoordinate N t y) i) /
      (c * Real.exp (-(sheInvarCenter β N * 0)) * D i *
        Q (ocyBrownianCoordinate N t 0) i)
    simp only [mul_zero, neg_zero, Real.exp_zero, mul_one,
      ocyBrownianCoordinate, zero_mul, add_zero]
    field_simp [ne_of_gt hc, ne_of_gt (hDi i), ne_of_gt (hpos i)]

end KPZHorizon
