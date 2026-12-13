module

public import KPZErgodicity.Frozen.Main.GreenShape.GreenExpandingBoxError
public import KPZErgodicity.Main.Shape.VelocityIntegralLaplace
public import KPZErgodicity.Frozen.Main.TiltedIntegralShape.TiltedVelocityIntegrand
public import GreensCDRP.GaussianAdapters.HeatKernel
public import KPZErgodicity.Frozen.Main.TiltedIntegralShape.VelocitySourceInterval
public import KPZErgodicity.Frozen.Main.TiltedIntegralShape.IsTiltedVelocityIntegral
public import Mathlib.MeasureTheory.Function.JacobianOneDim

@[expose] public section

namespace KPZErgodicity

open Filter
open scoped Topology ENNReal

/-- The Green box conclusion controls every logarithmic error in each sufficiently
large box (KE42, `int-shape2`). -/
theorem greenShapeLogError_eventually_le (z : PositiveGreenFunction) (C : ℝ)
    (hshape : Tendsto (greenExpandingBoxError z C) atTop (𝓝 0))
    (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ+ in atTop, ∀ p ∈ greenExpandingBox C n,
      |greenShapeLogError z p| ≤ δ * (n : ℝ) := by
  -- The normalized supremum is eventually below the requested tolerance.
  have he := (ENNReal.tendsto_nhds_zero.mp hshape) (ENNReal.ofReal δ)
    (ENNReal.ofReal_pos.mpr hδ)
  filter_upwards [he] with n hn p hp
  have hnpos : (0 : ℝ) < n := by exact_mod_cast n.pos
  have hsup : ENNReal.ofReal |greenShapeLogError z p| ≤
      ⨆ q : ↥(greenExpandingBox C n), ENNReal.ofReal |greenShapeLogError z q.1| :=
    le_iSup (fun q : ↥(greenExpandingBox C n) =>
      ENNReal.ofReal |greenShapeLogError z q.1|) ⟨p, hp⟩
  have hmul : ENNReal.ofReal ((n : ℝ)⁻¹) * ENNReal.ofReal |greenShapeLogError z p| ≤ greenExpandingBoxError z C n := by
    simpa only [greenExpandingBoxError, mul_comm] using mul_le_mul_left hsup (ENNReal.ofReal ((n : ℝ)⁻¹))
  have hle : ENNReal.ofReal ((n : ℝ)⁻¹ * |greenShapeLogError z p|) ≤
      ENNReal.ofReal δ := by
    rw [ENNReal.ofReal_mul (by positivity)]
    exact hmul.trans hn
  have hreal : (n : ℝ)⁻¹ * |greenShapeLogError z p| ≤ δ :=
    (ENNReal.ofReal_le_ofReal_iff hδ.le).mp hle
  -- Undo the normalization by the positive box radius.
  have := mul_le_mul_of_nonneg_left hreal hnpos.le
  convert this using 1 <;> field_simp

/-- The Green box conclusion gives a coordinate-linear logarithmic error bound
for all time-ordered points (KE42, `int-shape2`). -/
theorem greenShapeLogError_le_coordinate_sum (z : PositiveGreenFunction)
    (hshape : Tendsto (greenExpandingBoxError z 1) atTop (𝓝 0))
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (d u t x : ℝ) (hdt : d ≤ t),
      |greenShapeLogError z ⟨(d, u, t, x), hdt⟩| ≤
        δ * (K + |d| + |u| + |t| + |x|) := by
  -- Choose a box whose radius dominates the threshold and all coordinates.
  obtain ⟨N, hN⟩ := eventually_atTop.1 (greenShapeLogError_eventually_le z 1 hshape δ hδ)
  refine ⟨(N : ℝ) + 2, by positivity, ?_⟩
  intro d u t x hdt
  let R : ℝ := (N : ℝ) + |d| + |u| + |t| + |x|
  have hR : 0 ≤ R := by dsimp [R]; positivity
  let n : ℕ+ := ⟨Nat.ceil R + 1, by omega⟩
  have hnlo : R ≤ (n : ℝ) := by
    have hc := Nat.le_ceil R
    dsimp [n]
    push_cast
    linarith
  have hnhi : (n : ℝ) < R + 2 := by
    have hc := Nat.ceil_lt_add_one hR
    dsimp [n]
    push_cast
    linarith
  have hNle : N ≤ n := by
    have hnreal : (N : ℝ) ≤ (n : ℝ) := by
      dsimp [R] at hnlo
      have := abs_nonneg d; have := abs_nonneg u
      have := abs_nonneg t; have := abs_nonneg x
      linarith
    exact_mod_cast hnreal
  have hcoords : |d| ≤ (n : ℝ) ∧ |u| ≤ (n : ℝ) ∧
      |t| ≤ (n : ℝ) ∧ |x| ≤ (n : ℝ) := by
    dsimp [R] at hnlo
    have := abs_nonneg d; have := abs_nonneg u
    have := abs_nonneg t; have := abs_nonneg x
    have : (0 : ℝ) ≤ N := by positivity
    constructor <;> [skip; constructor] <;> [skip; skip; constructor] <;> linarith
  let p : ↥GreensCDRP.timeOrderedQuadruples := ⟨(d, u, t, x), hdt⟩
  have hp : p ∈ greenExpandingBox 1 n := by
    change d ≤ t ∧ d ∈ Set.Icc (-(1 * (n : ℝ))) (1 * (n : ℝ)) ∧
      t ∈ Set.Icc (-(1 * (n : ℝ))) (1 * (n : ℝ)) ∧
      u ∈ Set.Icc (-(1 * (n : ℝ))) (1 * (n : ℝ)) ∧
      x ∈ Set.Icc (-(1 * (n : ℝ))) (1 * (n : ℝ))
    simp only [one_mul, Set.mem_Icc]
    exact ⟨hdt, abs_le.mp hcoords.1, abs_le.mp hcoords.2.2.1,
      abs_le.mp hcoords.2.1, abs_le.mp hcoords.2.2.2⟩
  -- Apply the box estimate and replace its radius by the ceiling bound.
  have hb := hN n hNle p hp
  have hbound : (n : ℝ) ≤ (N : ℝ) + 2 + |d| + |u| + |t| + |x| := by
    dsimp [R] at hnhi
    linarith
  exact hb.trans (mul_le_mul_of_nonneg_left hbound hδ.le)

/-- Uniform scaled Green error for bounded terminal coordinates and all velocities
(KE42, `int-shape2`). -/
theorem greenShapeLogError_velocity_uniform (z : PositiveGreenFunction)
    (hshape : Tendsto (greenExpandingBoxError z 1) atTop (𝓝 0))
    (C η : ℝ) (hC : 0 ≤ C) (hη : 0 < η) :
    ∃ A : ℝ, 0 < A ∧ ∀ (a t x v : ℝ) ( _ha : A ≤ a)
      (_ht : |t| ≤ C) (_hx : |x| ≤ C) (hat : -a ≤ t),
      |greenShapeLogError z ⟨(-a, a * v, t, x), hat⟩| ≤
        η * a * (1 + v ^ 2) := by
  -- Apply the coordinate-linear bound with a small error coefficient.
  obtain ⟨K, hK, hbound⟩ :=
    greenShapeLogError_le_coordinate_sum z hshape (η / 8) (by positivity)
  let A : ℝ := max 1 (K + 2 * C + 1)
  refine ⟨A, lt_of_lt_of_le (by norm_num) (le_max_left _ _), ?_⟩
  intro a t x v ha ht hx hat
  have ha1 : 1 ≤ a := (le_max_left _ _).trans ha
  have haK : K + 2 * C + 1 ≤ a := (le_max_right _ _).trans ha
  have ha0 : 0 ≤ a := by linarith
  have hv : |v| ≤ 1 + v ^ 2 := by
    have h := sq_nonneg (|v| - 1 / 2)
    nlinarith [sq_abs v]
  have hscale : a * |v| ≤ a * (1 + v ^ 2) :=
    mul_le_mul_of_nonneg_left hv ha0
  have hbase := hbound (-a) (a * v) t x hat
  rw [abs_neg, abs_of_nonneg ha0, abs_mul, abs_of_nonneg ha0] at hbase
  have hsum : K + a + a * |v| + |t| + |x| ≤
      a * (2 + (1 + v ^ 2)) := by
    nlinarith [hscale]
  have hmul := mul_le_mul_of_nonneg_left hsum (show 0 ≤ η / 8 by positivity)
  have hsq : 0 ≤ v ^ 2 := sq_nonneg v
  have hpos : 0 ≤ η * a := mul_nonneg hη.le ha0
  nlinarith [mul_nonneg hpos hsq]

/-- The logarithm of the tilted Green integrand includes the heat-kernel term
and the normalized Green error (KE42, `int-shape2`). -/
theorem log_tiltedVelocityIntegrand (z : PositiveGreenFunction)
    (mu r t x w : ℝ) (hrt : r < t) :
    Real.log (tiltedVelocityIntegrand z.1 mu r t x hrt w) =
      -Real.log (Real.sqrt (2 * Real.pi * (t-r))) - (x-w)^2 / (2*(t-r)) -
      (t-r)/24 + greenShapeLogError z ⟨(r,w,t,x), hrt.le⟩ + mu*w := by
  -- Expand the heat factor and take logarithms of the positive factors.
  have hs : 0 < t-r := sub_pos.mpr hrt
  have hp : 0 < GreensCDRP.heat (t-r) (x-w) := GreensCDRP.HeatKernel.heat_pos hs _
  have hz : 0 < GreensCDRP.normalizedGreen z.1 1 r w t x hrt.le :=
    z.2 ⟨(r,w,t,x), hrt.le⟩
  have hsqrt : 0 < Real.sqrt (2 * Real.pi * (t-r)) := Real.sqrt_pos.mpr (by positivity)
  have hheat : Real.log (GreensCDRP.heat (t-r) (x-w)) =
      -Real.log (Real.sqrt (2 * Real.pi * (t-r))) - (x-w)^2 / (2*(t-r)) := by
    rw [GreensCDRP.HeatKernel.heat_eq_of_pos hs]
    simp only [Real.log_mul (inv_ne_zero hsqrt.ne') (Real.exp_ne_zero _),
      Real.log_inv, Real.log_exp]
    ring
  change Real.log ((GreensCDRP.heat (t-r) (x-w) *
    GreensCDRP.normalizedGreen z.1 1 r w t x hrt.le) * Real.exp (mu*w)) = _
  rw [Real.log_mul (mul_ne_zero hp.ne' hz.ne') (Real.exp_ne_zero _),
    Real.log_mul hp.ne' hz.ne', Real.log_exp, hheat]
  change _ = _ - _ - _ + (Real.log (GreensCDRP.normalizedGreen z.1 1 r w t x hrt.le) + _) + _
  ring

/-- The tilted Green integrand is continuous in its source coordinate (KE42,
`int-shape2`). -/
theorem continuous_tiltedVelocityIntegrand (z : PositiveGreenFunction)
    (mu r t x : ℝ) (hrt : r < t) :
    Continuous (tiltedVelocityIntegrand z.1 mu r t x hrt) := by
  -- The Green slab is continuous and the tilt is an exponential.
  unfold tiltedVelocityIntegrand
  exact ((greenSlab z.1 r t hrt).continuous.comp (by fun_prop)).mul (by fun_prop)

/-- The tilted Green integrand is strictly positive at ordered times (KE42,
`int-shape2`). -/
theorem tiltedVelocityIntegrand_pos (z : PositiveGreenFunction)
    (mu r t x w : ℝ) (hrt : r < t) :
    0 < tiltedVelocityIntegrand z.1 mu r t x hrt w := by
  -- Both the heat kernel and the normalized Green function are positive.
  change 0 < (GreensCDRP.heat (t-r) (x-w) *
    GreensCDRP.normalizedGreen z.1 1 r w t x hrt.le) * Real.exp (mu*w)
  exact mul_pos (mul_pos (GreensCDRP.HeatKernel.heat_pos (sub_pos.mpr hrt) _)
    (z.2 ⟨(r,w,t,x), hrt.le⟩)) (Real.exp_pos _)

/-- The Gaussian logarithmic prefactor is sublinear uniformly for durations
between half and twice the scaling time (KE42, `int-shape2`). -/
theorem gaussian_log_prefactor_uniform (η : ℝ) (hη : 0 < η) :
    ∃ A : ℝ, 0 < A ∧ ∀ a s : ℝ, A ≤ a → a / 2 ≤ s → s ≤ 2 * a →
      |Real.log (Real.sqrt (2 * Real.pi * s))| ≤ η * a := by
  -- A square-root bound is sublinear, and controls the logarithm.
  let A : ℝ := max 2 (max (1 / Real.pi + 2) (4 * Real.pi / η ^ 2 + 1))
  refine ⟨A, lt_of_lt_of_le (by norm_num) (le_max_left _ _), ?_⟩
  intro a s ha hslo hshi
  have ha2 : 2 ≤ a := (le_max_left _ _).trans ha
  have haK : 4 * Real.pi / η ^ 2 + 1 ≤ a := (le_max_right _ _).trans ((le_max_right _ _).trans ha)
  have haP : 1 / Real.pi + 2 ≤ a := (le_max_left _ _).trans ((le_max_right _ _).trans ha)
  have ha0 : 0 < a := by linarith
  have hs0 : 0 < s := by linarith
  have hb : 0 < 2 * Real.pi * s := by positivity
  have hb1 : 1 ≤ 2 * Real.pi * s := by
    have hpi := (div_le_iff₀ Real.pi_pos).mp (show 1 / Real.pi ≤ a by linarith)
    nlinarith
  have hroot1 : 1 ≤ Real.sqrt (2 * Real.pi * s) := by
    simpa using Real.sqrt_le_sqrt hb1
  have hroot0 : 0 < Real.sqrt (2 * Real.pi * s) := Real.sqrt_pos.mpr hb
  have hlog0 : 0 ≤ Real.log (Real.sqrt (2 * Real.pi * s)) := Real.log_nonneg hroot1
  have hlog : Real.log (Real.sqrt (2 * Real.pi * s)) ≤
      Real.sqrt (2 * Real.pi * s) := by
    have h := Real.log_le_sub_one_of_pos hroot0
    linarith
  have hηsq : 0 < η ^ 2 := sq_pos_of_pos hη
  have hcoef : 4 * Real.pi ≤ η ^ 2 * a := by
    have h := (div_le_iff₀ hηsq).mp (show 4 * Real.pi / η ^ 2 ≤ a by linarith)
    nlinarith
  have hsquare : 2 * Real.pi * s ≤ (η * a) ^ 2 := by
    have h := mul_le_mul_of_nonneg_left hcoef ha0.le
    have hpi : 0 ≤ Real.pi := Real.pi_pos.le
    nlinarith
  have hroot : Real.sqrt (2 * Real.pi * s) ≤ η * a := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · exact mul_nonneg hη.le ha0.le
    · exact hsquare
  rw [abs_of_nonneg hlog0]
  exact hlog.trans hroot

/-- The Gaussian quadratic term separates into the velocity rate and bounded
terminal-coordinate corrections (KE42, `int-shape2`). -/
theorem gaussian_scaled_quadratic_identity (a t x v : ℝ) (hs : a + t ≠ 0) :
    (x - a * v) ^ 2 / (2 * (a + t)) - a * v ^ 2 / 2 =
      -(a * t * v ^ 2) / (2 * (a + t)) -
        (a * x * v) / (a + t) + x ^ 2 / (2 * (a + t)) := by
  -- Expand the square and collect the terminal-coordinate terms.
  field_simp
  ring

/-- Bounded terminal coordinates change the scaled Gaussian quadratic by at
most a fixed multiple of `1 + v²`, uniformly over velocities (KE42, `int-shape2`). -/
theorem gaussian_scaled_quadratic_bound (C a t x v : ℝ) (hC : 0 ≤ C)
    (ha : 1 ≤ a) (hat : 2 * C ≤ a) (ht : |t| ≤ C) (hx : |x| ≤ C) :
    |(x - a * v) ^ 2 / (2 * (a + t)) - a * v ^ 2 / 2| ≤
      (3 * C + C ^ 2) * (1 + v ^ 2) := by
  -- The duration is at least half the scaling time.
  have ht' := abs_le.mp ht
  have hx' := abs_le.mp hx
  have hs : 0 < a + t := by linarith
  have ha0 : 0 ≤ a := by linarith
  have hratio : a ≤ 2 * (a + t) := by linarith
  have hcoef1 : |a * t / (2 * (a + t))| ≤ C := by
    rw [abs_div, abs_mul, abs_of_nonneg ha0, abs_of_pos (by positivity : 0 < 2 * (a + t))]
    apply (div_le_iff₀ (by positivity : 0 < 2 * (a + t))).2
    have h := mul_le_mul_of_nonneg_left ht ha0
    have h' := mul_le_mul_of_nonneg_left hratio hC
    nlinarith
  have hcoef2 : |a * x / (a + t)| ≤ 2 * C := by
    rw [abs_div, abs_mul, abs_of_nonneg ha0, abs_of_pos hs]
    apply (div_le_iff₀ hs).2
    have h := mul_le_mul_of_nonneg_left hx ha0
    have h' := mul_le_mul_of_nonneg_left hratio hC
    nlinarith
  have hcoef3 : |x ^ 2 / (2 * (a + t))| ≤ C ^ 2 := by
    rw [abs_of_nonneg (div_nonneg (sq_nonneg x) (by positivity))]
    apply (div_le_iff₀ (by positivity : 0 < 2 * (a + t))).2
    have hx2 : x ^ 2 ≤ C ^ 2 := by nlinarith
    have h := mul_nonneg (sq_nonneg C) (show 0 ≤ 2 * (a + t) - 1 by linarith)
    nlinarith
  -- Bound the linear and quadratic velocity corrections by the same weight.
  have hv : |v| ≤ 1 + v ^ 2 := by
    have h := sq_nonneg (|v| - 1 / 2)
    nlinarith [sq_abs v]
  have hv2 : 0 ≤ v ^ 2 := sq_nonneg v
  have h1 := mul_le_mul_of_nonneg_right hcoef1 hv2
  have h2 := mul_le_mul_of_nonneg_right hcoef2 (abs_nonneg v)
  have h3 := mul_le_mul_of_nonneg_left hv (show 0 ≤ 2 * C by positivity)
  rw [gaussian_scaled_quadratic_identity a t x v hs.ne']
  have htri := abs_add_le (-(a * t * v ^ 2) / (2 * (a + t)) -
    (a * x * v) / (a + t)) (x ^ 2 / (2 * (a + t)))
  have htri' : |-(a * t * v ^ 2) / (2 * (a + t)) - (a * x * v) / (a + t)| ≤ |-(a * t * v ^ 2) / (2 * (a + t))| + |(a * x * v) / (a + t)| := by
    simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (-(a * t * v ^ 2) / (2 * (a + t)))
      (-((a * x * v) / (a + t)))
  have heq1 : |-(a * t * v ^ 2) / (2 * (a + t))| =
      |a * t / (2 * (a + t))| * v ^ 2 := by
    rw [abs_div, abs_neg, abs_mul, abs_of_nonneg hv2, abs_div, abs_mul]
    ring
  have heq2 : |a * x * v / (a + t)| = |a * x / (a + t)| * |v| := by
    rw [abs_div, abs_mul, abs_div]
    ring
  rw [heq1] at htri'
  rw [heq2] at htri'
  have hC2 : 0 ≤ C ^ 2 := sq_nonneg C
  nlinarith [mul_nonneg hC hv2, mul_nonneg hC2 hv2]

/-- The logarithm of the tilted integrand has the uniform whole-line quadratic
rate envelope for bounded terminal coordinates (KE42, `int-shape2`). -/
theorem tiltedVelocityIntegrand_log_uniform (z : PositiveGreenFunction)
    (hshape : Tendsto (greenExpandingBoxError z 1) atTop (𝓝 0))
    (mu C η : ℝ) (hC : 0 ≤ C) (hη : 0 < η) :
    ∃ A : ℝ, 0 < A ∧ ∀ (a t x v : ℝ), A ≤ a → |t| ≤ C → |x| ≤ C →
      ∀ hrt : -a < t,
        |Real.log (tiltedVelocityIntegrand z.1 mu (-a) t x hrt (a*v)) -
          a * integralQuadraticRate mu v| ≤ η * a * (1 + v ^ 2) := by
  -- Choose one threshold for the Green error, Gaussian prefactor, and terminal terms.
  obtain ⟨Ag, hAg, hg⟩ := greenShapeLogError_velocity_uniform z hshape C (η/4) hC (by positivity)
  obtain ⟨Ap, hAp, hp⟩ := gaussian_log_prefactor_uniform (η/4) (by positivity)
  let K : ℝ := 3*C + C^2 + C
  let A : ℝ := max Ag (max Ap (max 1 (max (2*C) (4*K/η + 1))))
  refine ⟨A, lt_of_lt_of_le hAg (le_max_left _ _), ?_⟩
  intro a t x v ha ht hx hrt
  have hag : Ag ≤ a := (le_max_left _ _).trans ha
  have hap : Ap ≤ a := (le_max_left _ _).trans ((le_max_right _ _).trans ha)
  have ha1 : 1 ≤ a := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ha))
  have haC : 2*C ≤ a := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ha)))
  have haK : 4*K/η + 1 ≤ a := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ha)))
  have ht' := abs_le.mp ht
  have ha0 : 0 < a := by linarith
  have hslo : a/2 ≤ a+t := by linarith
  have hshi : a+t ≤ 2*a := by linarith
  have hgreen := abs_le.mp (hg a t x v hag ht hx hrt.le)
  have hpref := abs_le.mp (hp a (a+t) hap hslo hshi)
  have hquad := abs_le.mp (gaussian_scaled_quadratic_bound C a t x v hC ha1 haC ht hx)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hcoeff : K ≤ η*a/4 := by
    have h := (div_le_iff₀ hη).mp (show 4*K/η ≤ a by linarith)
    nlinarith
  have hw : 0 ≤ 1 + v^2 := by positivity
  have hweighted := mul_le_mul_of_nonneg_right hcoeff hw
  have hconst : C ≤ K := by dsimp [K]; nlinarith [sq_nonneg C]
  have hconst' : C ≤ η*a/4 := hconst.trans hcoeff
  have hweighted' : η*a/4 ≤ η*a/4 * (1+v^2) := by
    nlinarith [mul_nonneg (show 0 ≤ η*a/4 by positivity) (sq_nonneg v)]
  -- Combine the three errors with the explicit logarithm and rate.
  rw [log_tiltedVelocityIntegrand]
  have htime : t - -a = a + t := by ring
  rw [htime]
  dsimp [integralQuadraticRate]
  apply abs_le.mpr
  dsimp [K] at hweighted
  have hcw : 0 ≤ C * (1 + v^2) := mul_nonneg hC hw
  constructor <;> nlinarith only [hgreen.1, hgreen.2, hpref.1, hpref.2, hquad.1, hquad.2, hweighted, hweighted', ht'.1, ht'.2, hconst', hcw]

/-- The scaled tilted Green integrand satisfies the interval Laplace bounds,
including integrability and positive scaled mass (KE42, `int-shape2`). -/
theorem tiltedVelocityIntegrand_scaled_laplace (z : PositiveGreenFunction)
    (hshape : Tendsto (greenExpandingBoxError z 1) atTop (𝓝 0))
    (mu : ℝ) (I : VelocityInterval) (C eps : ℝ) (hC : 0 ≤ C) (heps : 0 < eps) :
    ∃ A : ℝ, 0 < A ∧ ∀ (a t x : ℝ), A ≤ a → |t| ≤ C → |x| ≤ C →
      ∀ hrt : -a < t,
        MeasureTheory.IntegrableOn (fun v => tiltedVelocityIntegrand z.1 mu (-a) t x hrt (a*v))
          (velocityInterval I) ∧
        Real.exp (a * (velocityIntervalRate mu I - eps)) ≤
          a * ∫ v in velocityInterval I, tiltedVelocityIntegrand z.1 mu (-a) t x hrt (a*v) ∧
        a * (∫ v in velocityInterval I, tiltedVelocityIntegrand z.1 mu (-a) t x hrt (a*v)) ≤
          Real.exp (a * (velocityIntervalRate mu I + eps)) := by
  -- Select the shared Laplace tolerance and the whole-line Green envelope.
  obtain ⟨η, l, u, L, hη, _, hL, _, hlap⟩ := velocityInterval_scaled_laplace_bounds mu I eps heps
  obtain ⟨B, hB, henv⟩ := tiltedVelocityIntegrand_log_uniform z hshape mu C η hC hη
  let A := max B L
  refine ⟨A, lt_of_lt_of_le hB (le_max_left _ _), ?_⟩
  intro a t x ha ht hx hrt
  have haB : B ≤ a := (le_max_left _ _).trans ha
  have haL : L ≤ a := (le_max_right _ _).trans ha
  let f : ℝ → ℝ := fun v => tiltedVelocityIntegrand z.1 mu (-a) t x hrt (a*v)
  have hf : Measurable f := by
    exact ((continuous_tiltedVelocityIntegrand z mu (-a) t x hrt).comp (by fun_prop)).measurable
  have hpos : ∀ v : ℝ, 0 < f v := fun v => tiltedVelocityIntegrand_pos z mu (-a) t x (a*v) hrt
  have hn : ∀ v ∈ velocityInterval I, 0 ≤ f v := fun v _ => (hpos v).le
  have hbounds : ∀ v : ℝ,
      Real.exp (a * (integralQuadraticRate mu v - η * (1+v^2))) ≤ f v ∧
      f v ≤ Real.exp (a * (integralQuadraticRate mu v + η * (1+v^2))) := by
    intro v
    have h := abs_le.mp (henv a t x v haB ht hx hrt)
    have hlo : a * (integralQuadraticRate mu v - η * (1+v^2)) ≤ Real.log (f v) := by
      dsimp [f]; nlinarith [h.1]
    have hhi : Real.log (f v) ≤ a * (integralQuadraticRate mu v + η * (1+v^2)) := by
      dsimp [f]; nlinarith [h.2]
    constructor
    · calc
        _ ≤ Real.exp (Real.log (f v)) := Real.exp_le_exp.mpr hlo
        _ = f v := Real.exp_log (hpos v)
    · calc
        f v = Real.exp (Real.log (f v)) := (Real.exp_log (hpos v)).symm
        _ ≤ _ := Real.exp_le_exp.mpr hhi
  -- Apply the upper and compact-interval lower Laplace estimates to the same function.
  have hup : ∀ v ∈ velocityInterval I, f v ≤ Real.exp (a *
      (integralQuadraticRate mu v + η * (1+v^2))) := fun v _ => (hbounds v).2
  have hlow : ∀ v ∈ Set.Icc l u, Real.exp (a *
      (integralQuadraticRate mu v - η * (1+v^2))) ≤ f v := fun v _ => (hbounds v).1
  obtain ⟨hupper, hlower⟩ := hlap a haL
  obtain ⟨hfi, _, hupper'⟩ := hupper f hf hn hup
  obtain ⟨_, _, hconv⟩ := hlower f hlow
  exact ⟨hfi, (hconv hf hn hup).2, hupper'⟩

/-- Positive scaling carries the velocity interval to its source interval and
preserves integrability. With integrability, the integral has Jacobian `|r|`
(KE42, `int-shape2`). -/
theorem velocitySourceInterval_change_of_variables (I : VelocityInterval)
    (r : Set.Iio (0 : ℝ)) (g : ℝ → ℝ) :
    (MeasureTheory.IntegrableOn g (velocitySourceInterval I r) ↔
      MeasureTheory.IntegrableOn (fun v => g (|r.1| * v)) (velocityInterval I)) ∧
    (MeasureTheory.IntegrableOn (fun v => g (|r.1| * v)) (velocityInterval I) →
      (∫ w in velocitySourceInterval I r, g w) =
        |r.1| * ∫ v in velocityInterval I, g (|r.1| * v)) := by
  -- Positive multiplication is a bijection from velocity to source coordinates.
  have ha : 0 < |r.1| := abs_pos.mpr (ne_of_lt r.2)
  have himage : (fun v : ℝ => |r.1| * v) '' velocityInterval I = velocitySourceInterval I r := by
    ext w
    constructor
    · rintro ⟨v, hv, rfl⟩
      change (|r.1| * v) / |r.1| ∈ velocityInterval I
      simpa only [mul_div_cancel_left₀ _ ha.ne'] using hv
    · intro hw
      refine ⟨w / |r.1|, hw, ?_⟩
      field_simp
  have hd : ∀ v ∈ velocityInterval I,
      HasDerivWithinAt (fun v : ℝ => |r.1| * v) |r.1| (velocityInterval I) v := by
    intro v _
    simpa using ((hasDerivAt_id v).const_mul |r.1|).hasDerivWithinAt
  have hinj : Set.InjOn (fun v : ℝ => |r.1| * v) (velocityInterval I) := by
    intro v _ u _ h
    exact mul_left_cancel₀ ha.ne' h
  -- Apply the one-dimensional Jacobian formula and remove the nonzero constant.
  have hi := MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul
    (measurableSet_velocityInterval I) hd hinj g
  have he := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    (measurableSet_velocityInterval I) hd hinj g
  rw [himage] at hi he
  simp only [abs_of_pos ha, smul_eq_mul] at hi he
  constructor
  · rw [hi]
    exact MeasureTheory.integrable_const_mul_iff (isUnit_iff_ne_zero.mpr ha.ne') _
  · intro _
    simpa only [MeasureTheory.integral_const_mul] using he

/-- The Green shape conclusion implies the tilted integral estimate for a fixed
positive Green function (KE42, `int-shape2`). -/
theorem tilted_integral_shape_from_green_shape (z : PositiveGreenFunction)
    (hshape : ∀ C : ℝ, 0 < C → Tendsto (greenExpandingBoxError z C) atTop (𝓝 0)) :
    ∀ (mu : ℝ) (I : VelocityInterval) (C : ℝ), 0 < C →
      ∀ eps : ℝ, 0 < eps → ∃ R : Set.Iio (0 : ℝ),
        ∀ r : Set.Iio (0 : ℝ), r.1 ≤ R.1 →
          ∀ t ∈ Set.Icc (-C) C, ∀ x ∈ Set.Icc (-C) C,
            ∃ mass : Set.Ioi (0 : ℝ), is_tilted_velocity_integral z.1 mu I r t x mass ∧
              Real.log mass.1 ≤ eps * |r.1| + (|mu| + 4) * |x| +
                |r.1| * velocityIntervalRate mu I ∧
              -eps * |r.1| - (|mu| + 4) * |x| + |r.1| * velocityIntervalRate mu I ≤
                Real.log mass.1 := by
  intro mu I C hC eps heps
  -- The Laplace estimate supplies one cutoff shared by all terminal points.
  obtain ⟨A, hA, hlap⟩ := tiltedVelocityIntegrand_scaled_laplace z
    (hshape 1 (by norm_num)) mu I C eps hC.le heps
  let R : Set.Iio (0 : ℝ) := ⟨-max A (C+1), by
    change -max A (C+1) < 0
    have h := le_max_left A (C+1)
    linarith⟩
  refine ⟨R, ?_⟩
  intro r hr t ht x hx
  have har : |r.1| = -r.1 := abs_of_neg r.2
  have haA : A ≤ |r.1| := by
    have h := le_max_left A (C+1)
    change r.1 ≤ -max A (C+1) at hr
    rw [har]
    linarith
  have haC : C+1 ≤ |r.1| := by
    have h := le_max_right A (C+1)
    change r.1 ≤ -max A (C+1) at hr
    rw [har]
    linarith
  have hrt : r.1 < t := by
    rw [har] at haC
    rcases ht with ⟨ht1, ht2⟩
    linarith
  have ht' : |t| ≤ C := abs_le.mpr ht
  have hx' : |x| ≤ C := abs_le.mpr hx
  have hneg : -|r.1| = r.1 := by rw [har]; ring
  have hl := hlap |r.1| t x haA ht' hx' (by rw [hneg]; exact hrt)
  simp only [hneg] at hl
  -- Transfer integrability and the two bounds through the positive scaling map.
  let g := tiltedVelocityIntegrand z.1 mu r.1 t x hrt
  have hchange := velocitySourceInterval_change_of_variables I r g
  have hi : MeasureTheory.IntegrableOn g (velocitySourceInterval I r) := hchange.1.mpr hl.1
  have heq := hchange.2 hl.1
  have hmasslower : Real.exp (|r.1| * (velocityIntervalRate mu I - eps)) ≤
      ∫ w in velocitySourceInterval I r, g w := by rw [heq]; exact hl.2.1
  have hmassupper : (∫ w in velocitySourceInterval I r, g w) ≤
      Real.exp (|r.1| * (velocityIntervalRate mu I + eps)) := by rw [heq]; exact hl.2.2
  have hmasspos : 0 < ∫ w in velocitySourceInterval I r, g w :=
    (Real.exp_pos _).trans_le hmasslower
  let mass : Set.Ioi (0 : ℝ) := ⟨∫ w in velocitySourceInterval I r, g w, hmasspos⟩
  refine ⟨mass, ⟨hrt, hi, rfl⟩, ?_⟩
  -- Taking logarithms gives the stronger estimate without the spatial allowance.
  have hlo := Real.log_le_log (Real.exp_pos _) hmasslower
  have hhi := Real.log_le_log hmasspos hmassupper
  rw [Real.log_exp] at hlo hhi
  have hallow : 0 ≤ (|mu| + 4) * |x| := by positivity
  constructor
  · change Real.log (∫ w in velocitySourceInterval I r, g w) ≤ _
    nlinarith
  · change _ ≤ Real.log (∫ w in velocitySourceInterval I r, g w)
    nlinarith

end KPZErgodicity

end
