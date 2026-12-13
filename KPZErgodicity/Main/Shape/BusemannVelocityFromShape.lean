module

public import KPZErgodicity.Main.Shape.TiltedVelocityFromGreenShape
public import KPZErgodicity.Frozen.Main.CocycleShape.CocycleExpandingBoxError
public import KPZErgodicity.Frozen.Main.BusemannIntegralShape.IsBusemannVelocityIntegral

@[expose] public section

namespace KPZErgodicity

open Filter
open scoped Topology ENNReal

/-- The normalized cocycle box error controls each point of a sufficiently large
box (KE42, `int-shape`). -/
theorem cocycleShapeLogError_eventually_le (b : ContinuousCocycle) (mu : ℝ)
    (hshape : Tendsto (cocycleExpandingBoxError b mu 1) atTop (𝓝 0))
    (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ+ in atTop, ∀ q ∈ cocycleExpandingBox 1 n,
      |cocycleShapeError b mu q| ≤ δ * (n : ℝ) := by
  -- The normalized supremum bounds each point in the box.
  have he := (ENNReal.tendsto_nhds_zero.mp hshape) (ENNReal.ofReal δ)
    (ENNReal.ofReal_pos.mpr hδ)
  filter_upwards [he] with n hn q hq
  have hnpos : (0 : ℝ) < n := by exact_mod_cast n.pos
  have hsup : ENNReal.ofReal |cocycleShapeError b mu q| ≤
      ⨆ p : ↥(cocycleExpandingBox 1 n), ENNReal.ofReal |cocycleShapeError b mu p.1| :=
    le_iSup (fun p : ↥(cocycleExpandingBox 1 n) =>
      ENNReal.ofReal |cocycleShapeError b mu p.1|) ⟨q, hq⟩
  have hmul : ENNReal.ofReal ((n : ℝ)⁻¹) * ENNReal.ofReal |cocycleShapeError b mu q| ≤
      cocycleExpandingBoxError b mu 1 n := by
    simpa only [cocycleExpandingBoxError, mul_comm] using
      mul_le_mul_left hsup (ENNReal.ofReal ((n : ℝ)⁻¹))
  have hle : ENNReal.ofReal ((n : ℝ)⁻¹ * |cocycleShapeError b mu q|) ≤
      ENNReal.ofReal δ := by
    rw [ENNReal.ofReal_mul (by positivity)]
    exact hmul.trans hn
  have hreal : (n : ℝ)⁻¹ * |cocycleShapeError b mu q| ≤ δ :=
    (ENNReal.ofReal_le_ofReal_iff hδ.le).mp hle
  -- Undo the normalization using the positive box radius.
  have h := mul_le_mul_of_nonneg_left hreal hnpos.le
  convert h using 1 <;> field_simp

/-- The cocycle box estimate gives a uniform quadratic-weighted error at equal
source times (KE42, `int-shape`). -/
theorem cocycleShapeError_velocity_uniform (b : ContinuousCocycle) (mu : ℝ)
    (hshape : Tendsto (cocycleExpandingBoxError b mu 1) atTop (𝓝 0))
    (η : ℝ) (hη : 0 < η) :
    ∃ A : ℝ, 0 < A ∧ ∀ a v : ℝ, A ≤ a →
      |cocycleShapeError b mu ((-a, 0), (-a, a*v))| ≤ η*a*(1+v^2) := by
  -- Select a large box with radius bounded by the sum of the coordinates.
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (cocycleShapeLogError_eventually_le b mu hshape (η/4) (by positivity))
  let A : ℝ := max 1 ((N : ℝ) + 2)
  refine ⟨A, lt_of_lt_of_le (by norm_num) (le_max_left _ _), ?_⟩
  intro a v ha
  have ha1 : 1 ≤ a := (le_max_left _ _).trans ha
  have haN : (N : ℝ) + 2 ≤ a := (le_max_right _ _).trans ha
  have ha0 : 0 ≤ a := by linarith
  let R : ℝ := (N : ℝ) + a + |a*v|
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
      have := abs_nonneg (a*v)
      linarith
    exact_mod_cast hnreal
  have hbox : ((-a, 0), (-a, a*v)) ∈ cocycleExpandingBox 1 n := by
    change |-a| ≤ 1 * (n : ℝ) ∧ |(0 : ℝ)| ≤ 1 * (n : ℝ) ∧
      |-a| ≤ 1 * (n : ℝ) ∧ |a*v| ≤ 1 * (n : ℝ)
    simp only [one_mul, abs_neg, abs_zero, abs_of_nonneg ha0]
    dsimp [R] at hnlo
    have hn0 : (0 : ℝ) ≤ N := by positivity
    have hv := abs_nonneg (a*v)
    constructor <;> [skip; constructor] <;> [skip; skip; constructor] <;> linarith
  have hb := hN n hNle _ hbox
  have hv : |v| ≤ 1 + v^2 := by
    have h := sq_nonneg (|v| - 1/2)
    nlinarith [sq_abs v]
  have hscale := mul_le_mul_of_nonneg_left hv ha0
  have hn : (n : ℝ) ≤ a * (4 * (1+v^2)) := by
    dsimp [R] at hnhi
    rw [abs_mul, abs_of_nonneg ha0] at hnhi
    have hv2 := sq_nonneg v
    have h := mul_nonneg ha0 hv2
    nlinarith
  -- Apply the box estimate and absorb the linear velocity into the quadratic weight.
  have hm := mul_le_mul_of_nonneg_left hn (show 0 ≤ η/4 by positivity)
  nlinarith


/-- The literal Busemann integrand is continuous in its source coordinate
(KE42, `int-shape`). -/
theorem continuous_busemannVelocityIntegrand (z : PositiveGreenFunction)
    (b : SignedCocycle) (mu : ℝ) (sig : BusemannSign) (r t x : ℝ) (hrt : r < t) :
    Continuous (busemannVelocityIntegrand z.1 b mu sig r t x hrt) := by
  -- Compose the continuous cocycle with the equal-time coordinates.
  unfold busemannVelocityIntegrand
  apply Continuous.mul ((greenSlab z.1 r t hrt).continuous.comp (by fun_prop))
  exact Real.continuous_exp.comp ((b mu sig).continuous.comp (by fun_prop))

/-- The literal Busemann integrand is positive at ordered times (KE42,
`int-shape`). -/
theorem busemannVelocityIntegrand_pos (z : PositiveGreenFunction)
    (b : SignedCocycle) (mu : ℝ) (sig : BusemannSign) (r t x w : ℝ) (hrt : r < t) :
    0 < busemannVelocityIntegrand z.1 b mu sig r t x hrt w := by
  -- The Green factor and the exponential are positive.
  change 0 < (GreensCDRP.heat (t-r) (x-w) *
    GreensCDRP.normalizedGreen z.1 1 r w t x hrt.le) * _
  exact mul_pos (mul_pos (GreensCDRP.HeatKernel.heat_pos (sub_pos.mpr hrt) _)
    (z.2 ⟨(r,w,t,x), hrt.le⟩)) (Real.exp_pos _)

/-- The logarithmic difference from the tilted integrand is the equal-time
cocycle shape error (KE42, `int-shape`). -/
theorem log_busemannVelocityIntegrand_sub_log_tilted (z : PositiveGreenFunction)
    (b : SignedCocycle) (mu : ℝ) (sig : BusemannSign) (r t x w : ℝ) (hrt : r < t) :
    Real.log (busemannVelocityIntegrand z.1 b mu sig r t x hrt w) -
      Real.log (tiltedVelocityIntegrand z.1 mu r t x hrt w) =
        cocycleShapeError (b mu sig) mu ((r, 0), (r, w)) := by
  -- Expand the logarithms of the common positive Green factor and exponentials.
  have hg : 0 < greenSlab z.1 r t hrt (w,x) := by
    change 0 < GreensCDRP.heat (t-r) (x-w) *
      GreensCDRP.normalizedGreen z.1 1 r w t x hrt.le
    exact mul_pos (GreensCDRP.HeatKernel.heat_pos (sub_pos.mpr hrt) _)
      (z.2 ⟨(r,w,t,x), hrt.le⟩)
  unfold busemannVelocityIntegrand tiltedVelocityIntegrand cocycleShapeError
  rw [Real.log_mul hg.ne' (Real.exp_ne_zero _),
    Real.log_mul hg.ne' (Real.exp_ne_zero _), Real.log_exp, Real.log_exp]
  simp only [sub_self, mul_zero, sub_zero]
  ring

/-- Green shape and the equal-time velocity envelope give the whole-line
logarithmic rate bound for the literal Busemann integrand (KE42, `int-shape`). -/
private theorem busemannVelocityIntegrand_log_uniform_of_velocity (z : PositiveGreenFunction)
    (b : SignedCocycle) (mu : ℝ) (sig : BusemannSign)
    (hg : Tendsto (greenExpandingBoxError z 1) atTop (𝓝 0))
    (hvel : ∀ η : ℝ, 0 < η → ∃ A : ℝ, 0 < A ∧ ∀ a v : ℝ, A ≤ a →
      |b mu sig ((-a,0),(-a,a*v)) - mu*(a*v)| ≤ η*a*(1+v^2))
    (C η : ℝ) (hC : 0 ≤ C) (hη : 0 < η) :
    ∃ A : ℝ, 0 < A ∧ ∀ (a t x v : ℝ), A ≤ a → |t| ≤ C → |x| ≤ C →
      ∀ hrt : -a < t,
        |Real.log (busemannVelocityIntegrand z.1 b mu sig (-a) t x hrt (a*v)) -
          a * integralQuadraticRate mu v| ≤ η * a * (1+v^2) := by
  -- Combine the tilted envelope and equal-time cocycle error at a common cutoff.
  obtain ⟨A, hA, ht⟩ := tiltedVelocityIntegrand_log_uniform z hg mu C (η/2) hC (by positivity)
  obtain ⟨B, hB, hc⟩ := hvel (η/2) (by positivity)
  refine ⟨max A B, lt_of_lt_of_le hA (le_max_left _ _), ?_⟩
  intro a t x v ha htc hxc hrt
  have ht' := abs_le.mp (ht a t x v ((le_max_left _ _).trans ha) htc hxc hrt)
  have hc' := abs_le.mp (hc a v ((le_max_right _ _).trans ha))
  have hid := log_busemannVelocityIntegrand_sub_log_tilted z b mu sig (-a) t x (a*v) hrt
  simp only [cocycleShapeError, sub_self, mul_zero, sub_zero] at hid
  apply abs_le.mpr
  constructor <;> nlinarith only [ht'.1, ht'.2, hc'.1, hc'.2, hid]

/-- Convert the cocycle box-shape estimate to the explicit equal-time velocity
envelope used by the Busemann integral estimates. -/
private theorem cocycleShapeError_velocity_uniform_of_box
    (b : ContinuousCocycle) (mu : ℝ)
    (hb : Tendsto (cocycleExpandingBoxError b mu 1) atTop (𝓝 0)) :
    ∀ η : ℝ, 0 < η → ∃ A : ℝ, 0 < A ∧ ∀ a v : ℝ, A ≤ a →
      |b ((-a,0),(-a,a*v)) - mu*(a*v)| ≤ η*a*(1+v^2) := by
  intro η hη
  obtain ⟨A, hA, hbound⟩ := cocycleShapeError_velocity_uniform b mu hb η hη
  refine ⟨A, hA, ?_⟩
  intro a v ha
  simpa [cocycleShapeError] using hbound a v ha

/-- The cocycle box estimate gives the whole-line logarithmic envelope for the
literal Busemann integrand (KE42, `int-shape`). -/
theorem busemannVelocityIntegrand_log_uniform (z : PositiveGreenFunction)
    (b : SignedCocycle) (mu : ℝ) (sig : BusemannSign)
    (hg : Tendsto (greenExpandingBoxError z 1) atTop (𝓝 0))
    (hb : Tendsto (cocycleExpandingBoxError (b mu sig) mu 1) atTop (𝓝 0))
    (C η : ℝ) (hC : 0 ≤ C) (hη : 0 < η) :
    ∃ A : ℝ, 0 < A ∧ ∀ (a t x v : ℝ), A ≤ a → |t| ≤ C → |x| ≤ C →
      ∀ hrt : -a < t,
        |Real.log (busemannVelocityIntegrand z.1 b mu sig (-a) t x hrt (a*v)) -
          a * integralQuadraticRate mu v| ≤ η * a * (1+v^2) := by
  exact busemannVelocityIntegrand_log_uniform_of_velocity z b mu sig hg
    (cocycleShapeError_velocity_uniform_of_box (b mu sig) mu hb) C η hC hη



/-- Green shape and the equal-time velocity envelope give the scaled interval
Laplace bounds for the Busemann integrand (KE42, `int-shape`). -/
private theorem busemannVelocityIntegrand_scaled_laplace_of_velocity (z : PositiveGreenFunction)
    (b : SignedCocycle) (mu : ℝ) (sig : BusemannSign)
    (hvel : ∀ η : ℝ, 0 < η → ∃ A : ℝ, 0 < A ∧ ∀ a v : ℝ, A ≤ a →
      |b mu sig ((-a,0),(-a,a*v)) - mu*(a*v)| ≤ η*a*(1+v^2))
    (hshape : Tendsto (greenExpandingBoxError z 1) atTop (𝓝 0))
    (I : VelocityInterval) (C eps : ℝ) (hC : 0 ≤ C) (heps : 0 < eps) :
    ∃ A : ℝ, 0 < A ∧ ∀ (a t x : ℝ), A ≤ a → |t| ≤ C → |x| ≤ C →
      ∀ hrt : -a < t,
        MeasureTheory.IntegrableOn (fun v => busemannVelocityIntegrand z.1 b mu sig (-a) t x hrt (a*v))
          (velocityInterval I) ∧
        Real.exp (a * (velocityIntervalRate mu I - eps)) ≤
          a * ∫ v in velocityInterval I, busemannVelocityIntegrand z.1 b mu sig (-a) t x hrt (a*v) ∧
        a * (∫ v in velocityInterval I, busemannVelocityIntegrand z.1 b mu sig (-a) t x hrt (a*v)) ≤
          Real.exp (a * (velocityIntervalRate mu I + eps)) := by
  -- Select the shared Laplace tolerance and the whole-line Green envelope.
  obtain ⟨η, l, u, L, hη, _, hL, _, hlap⟩ := velocityInterval_scaled_laplace_bounds mu I eps heps
  obtain ⟨B, hB, henv⟩ := busemannVelocityIntegrand_log_uniform_of_velocity z b mu sig hshape hvel C η hC hη
  let A := max B L
  refine ⟨A, lt_of_lt_of_le hB (le_max_left _ _), ?_⟩
  intro a t x ha ht hx hrt
  have haB : B ≤ a := (le_max_left _ _).trans ha
  have haL : L ≤ a := (le_max_right _ _).trans ha
  let f : ℝ → ℝ := fun v => busemannVelocityIntegrand z.1 b mu sig (-a) t x hrt (a*v)
  have hf : Measurable f := by
    exact ((continuous_busemannVelocityIntegrand z b mu sig (-a) t x hrt).comp (by fun_prop)).measurable
  have hpos : ∀ v : ℝ, 0 < f v := fun v => busemannVelocityIntegrand_pos z b mu sig (-a) t x (a*v) hrt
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

/-- The cocycle box estimate implies the scaled Busemann interval Laplace
bounds (KE42, `int-shape`). -/
theorem busemannVelocityIntegrand_scaled_laplace (z : PositiveGreenFunction)
    (b : SignedCocycle) (mu : ℝ) (sig : BusemannSign)
    (hb : Tendsto (cocycleExpandingBoxError (b mu sig) mu 1) atTop (𝓝 0))
    (hshape : Tendsto (greenExpandingBoxError z 1) atTop (𝓝 0))
    (I : VelocityInterval) (C eps : ℝ) (hC : 0 ≤ C) (heps : 0 < eps) :
    ∃ A : ℝ, 0 < A ∧ ∀ (a t x : ℝ), A ≤ a → |t| ≤ C → |x| ≤ C →
      ∀ hrt : -a < t,
        MeasureTheory.IntegrableOn (fun v => busemannVelocityIntegrand z.1 b mu sig (-a) t x hrt (a*v))
          (velocityInterval I) ∧
        Real.exp (a * (velocityIntervalRate mu I - eps)) ≤
          a * ∫ v in velocityInterval I, busemannVelocityIntegrand z.1 b mu sig (-a) t x hrt (a*v) ∧
        a * (∫ v in velocityInterval I, busemannVelocityIntegrand z.1 b mu sig (-a) t x hrt (a*v)) ≤
          Real.exp (a * (velocityIntervalRate mu I + eps)) := by
  exact busemannVelocityIntegrand_scaled_laplace_of_velocity z b mu sig
    (cocycleShapeError_velocity_uniform_of_box (b mu sig) mu hb) hshape I C eps hC heps



/-- The fixed Green and signed cocycle shape estimates imply the Busemann
interval integral estimate (KE42, `int-shape`). -/
private theorem busemann_integral_shape_from_velocity (z : PositiveGreenFunction)
    (b : SignedCocycle) (mu : ℝ) (sig : BusemannSign)
    (hshape : Tendsto (greenExpandingBoxError z 1) atTop (𝓝 0))
    (hvel : ∀ η : ℝ, 0 < η → ∃ A : ℝ, 0 < A ∧ ∀ a v : ℝ, A ≤ a →
      |b mu sig ((-a,0),(-a,a*v)) - mu*(a*v)| ≤ η*a*(1+v^2)) :
    ∀ (I : VelocityInterval) (C : ℝ), 0 < C →
      ∀ eps : ℝ, 0 < eps → ∃ R : Set.Iio (0 : ℝ),
        ∀ r : Set.Iio (0 : ℝ), r.1 ≤ R.1 →
          ∀ t ∈ Set.Icc (-C) C, ∀ x ∈ Set.Icc (-C) C,
            ∃ mass : Set.Ioi (0 : ℝ), is_busemann_velocity_integral z.1 b mu sig I r t x mass ∧
              Real.log mass.1 ≤ eps * |r.1| + (|mu| + 4) * |x| +
                |r.1| * velocityIntervalRate mu I ∧
              -eps * |r.1| - (|mu| + 4) * |x| + |r.1| * velocityIntervalRate mu I ≤
                Real.log mass.1 := by
  intro I C hC eps heps
  -- The Laplace estimate supplies one cutoff shared by all terminal points.
  obtain ⟨A, hA, hlap⟩ := busemannVelocityIntegrand_scaled_laplace_of_velocity z b mu sig hvel
    hshape I C eps hC.le heps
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
  let g := busemannVelocityIntegrand z.1 b mu sig r.1 t x hrt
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

/-- The spatial equal-time velocity envelope and Green shape give the Busemann
interval integral estimate (KE42, `int-shape`). -/
theorem busemann_integral_shape_from_spatial_velocity (z : PositiveGreenFunction)
    (b : SignedCocycle) (mu : ℝ) (sig : BusemannSign)
    (hshape : Tendsto (greenExpandingBoxError z 1) atTop (𝓝 0))
    (hvel : ∀ η : ℝ, 0 < η → ∃ A : ℝ, 0 < A ∧ ∀ a v : ℝ, A ≤ a →
      |b mu sig ((-a,0),(-a,a*v)) - mu*(a*v)| ≤ η*a*(1+v^2)) :
    ∀ (I : VelocityInterval) (C : ℝ), 0 < C →
      ∀ eps : ℝ, 0 < eps → ∃ R : Set.Iio (0 : ℝ),
        ∀ r : Set.Iio (0 : ℝ), r.1 ≤ R.1 →
          ∀ t ∈ Set.Icc (-C) C, ∀ x ∈ Set.Icc (-C) C,
            ∃ mass : Set.Ioi (0 : ℝ), is_busemann_velocity_integral z.1 b mu sig I r t x mass ∧
              Real.log mass.1 ≤ eps * |r.1| + (|mu| + 4) * |x| +
                |r.1| * velocityIntervalRate mu I ∧
              -eps * |r.1| - (|mu| + 4) * |x| + |r.1| * velocityIntervalRate mu I ≤
                Real.log mass.1 := by
  exact busemann_integral_shape_from_velocity z b mu sig hshape hvel

/-- The fixed Green and signed cocycle shape estimates imply the Busemann
interval integral estimate (KE42, `int-shape`). -/
theorem busemann_integral_shape_from_shapes (z : PositiveGreenFunction)
    (b : SignedCocycle) (mu : ℝ) (sig : BusemannSign)
    (hshape : Tendsto (greenExpandingBoxError z 1) atTop (𝓝 0))
    (hb : Tendsto (cocycleExpandingBoxError (b mu sig) mu 1) atTop (𝓝 0)) :
    ∀ (I : VelocityInterval) (C : ℝ), 0 < C →
      ∀ eps : ℝ, 0 < eps → ∃ R : Set.Iio (0 : ℝ),
        ∀ r : Set.Iio (0 : ℝ), r.1 ≤ R.1 →
          ∀ t ∈ Set.Icc (-C) C, ∀ x ∈ Set.Icc (-C) C,
            ∃ mass : Set.Ioi (0 : ℝ), is_busemann_velocity_integral z.1 b mu sig I r t x mass ∧
              Real.log mass.1 ≤ eps * |r.1| + (|mu| + 4) * |x| +
                |r.1| * velocityIntervalRate mu I ∧
              -eps * |r.1| - (|mu| + 4) * |x| + |r.1| * velocityIntervalRate mu I ≤
                Real.log mass.1 := by
  exact busemann_integral_shape_from_spatial_velocity z b mu sig hshape
    (cocycleShapeError_velocity_uniform_of_box (b mu sig) mu hb)

end KPZErgodicity

end
