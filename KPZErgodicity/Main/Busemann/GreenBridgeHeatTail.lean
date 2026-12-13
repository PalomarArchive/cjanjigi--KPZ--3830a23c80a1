module

public import KPZErgodicity.Main.Busemann.GreenBridgeMoments
public import GreensCDRP.InitialConditions.HeatConvolution

@[expose] public section

/-! # Deterministic heat bridge exterior bound

Source label: `runs/KM-PROVE-BUSEMANN-SHIFT-ASSEMBLY/source-time-plan.md`,
deterministic Gaussian tail step. -/

open MeasureTheory

namespace KPZErgodicity

/-- The heat bridge ratio is integrable on any measurable or nonmeasurable
set when both time gaps are positive; this uses
`GreensCDRP.integral_heat_mul_heat`. -/
theorem heat_bridge_ratio_integrableOn (Δ s v y : ℝ) (hΔ : 0 < Δ)
    (hs : 0 < s) (E : Set ℝ) :
    IntegrableOn (fun u : ℝ => GreensCDRP.heat Δ (u - v) *
      GreensCDRP.heat s (y - u) / GreensCDRP.heat (Δ + s) (y - v)) E := by
  -- Convolution supplies integrability of the positive-gap product.
  have hi := (GreensCDRP.integral_heat_mul_heat s Δ hs hΔ y v).1
  have hi' : Integrable (fun u : ℝ => GreensCDRP.heat Δ (u - v) *
      GreensCDRP.heat s (y - u) / GreensCDRP.heat (Δ + s) (y - v)) := by
    simpa only [mul_comm] using hi.div_const (GreensCDRP.heat (Δ + s) (y - v))
  exact hi'.integrableOn

/-- In the deterministic tail step, an exterior point is separated from the
center by the smaller band gap, after accounting for the fixed displacement;
source label: deterministic Gaussian tail step in `source-time-plan.md`. -/
theorem heat_bridge_exterior_distance (ℓ p h b L u : ℝ)
    (hℓp : ℓ < p) (hph : p < h) (hL : 0 ≤ L)
    (hu : u ∈ (Set.Ioo (ℓ * L) (h * L))ᶜ) :
    0 < min (p - ℓ) (h - p) ∧
      min (p - ℓ) (h - p) * L ≤ |u - (p * L + b)| + |b| := by
  refine ⟨lt_min (sub_pos.mpr hℓp) (sub_pos.mpr hph), ?_⟩
  have hg₁ : min (p - ℓ) (h - p) ≤ p - ℓ := min_le_left _ _
  have hg₂ : min (p - ℓ) (h - p) ≤ h - p := min_le_right _ _
  have hm₁ := mul_le_mul_of_nonneg_right hg₁ hL
  have hm₂ := mul_le_mul_of_nonneg_right hg₂ hL
  have hu' : u ≤ ℓ * L ∨ h * L ≤ u := by
    simpa only [Set.mem_compl_iff, Set.mem_Ioo, not_and_or, not_lt] using hu
  have ha := le_abs_self (u - (p * L + b))
  have hb := neg_le_abs (u - (p * L + b))
  have hc := le_abs_self b
  have hd := neg_le_abs b
  rcases hu' with hu | hu <;> nlinarith

/-- A Gaussian integrated outside a fixed radius retains half its exponent;
this is the Gaussian integration step in `source-time-plan.md`. -/
theorem heat_bridge_gaussian_tail (a v R : ℝ) (ha : 0 < a) (hR : 0 ≤ R)
    (E : Set ℝ) (hE : MeasurableSet E) (hfar : ∀ u ∈ E, R ≤ |u - v|) :
    IntegrableOn (fun u : ℝ => Real.exp (-a * (u - v) ^ 2)) E ∧
    (∫ u in E, Real.exp (-a * (u - v) ^ 2)) ≤
      Real.exp (-(a / 2) * R ^ 2) * Real.sqrt (Real.pi / (a / 2)) := by
  have hi : Integrable (fun u : ℝ => Real.exp (-a * (u - v) ^ 2)) := by
    simpa only [Function.comp_def] using (integrable_exp_neg_mul_sq ha).comp_sub_right v
  have hj : Integrable (fun u : ℝ => Real.exp (-(a / 2) * (u - v) ^ 2)) := by
    simpa only [Function.comp_def] using
      (integrable_exp_neg_mul_sq (show 0 < a / 2 by positivity)).comp_sub_right v
  refine ⟨hi.integrableOn, ?_⟩
  have hp (u : ℝ) (hu : u ∈ E) :
      Real.exp (-a * (u - v) ^ 2) ≤
        Real.exp (-(a / 2) * R ^ 2) * Real.exp (-(a / 2) * (u - v) ^ 2) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hsq : R ^ 2 ≤ (u - v) ^ 2 := by
      have hx := hfar u hu
      nlinarith [sq_abs (u - v)]
    nlinarith
  calc
    _ ≤ ∫ u in E, Real.exp (-(a / 2) * R ^ 2) *
        Real.exp (-(a / 2) * (u - v) ^ 2) :=
      setIntegral_mono_on hi.integrableOn (hj.const_mul _).integrableOn hE hp
    _ ≤ ∫ u : ℝ, Real.exp (-(a / 2) * R ^ 2) *
        Real.exp (-(a / 2) * (u - v) ^ 2) :=
      integral_mono_measure Measure.restrict_le_self (by filter_upwards with u; positivity)
        (hj.const_mul _)
    _ = _ := by
      rw [integral_const_mul, integral_sub_right_eq_self
        (fun x : ℝ => Real.exp (-(a / 2) * x ^ 2)) v, integral_gaussian]

/-- The positive-duration heat formula bounds the bridge by a fixed-variance
Gaussian when the growing duration exceeds the fixed gap. Source label:
`source-time-plan.md`, deterministic Gaussian tail step; uses
`GreensCDRP.HeatKernel.heat_eq_of_pos`. -/
theorem heat_bridge_pointwise_gaussian_bound (Δ s v y u : ℝ)
    (hΔ : 0 < Δ) (hΔs : Δ ≤ s) :
    GreensCDRP.heat Δ (u - v) * GreensCDRP.heat s (y - u) /
        GreensCDRP.heat (Δ + s) (y - v) ≤
      (2 / Real.sqrt (2 * Real.pi * Δ)) *
        Real.exp ((y - v) ^ 2 / (2 * (Δ + s))) *
        Real.exp (-(1 / (2 * Δ)) * (u - v) ^ 2) := by
  have hs : 0 < s := hΔ.trans_le hΔs
  have hsum : 0 < Δ + s := add_pos hΔ hs
  have hA : 0 < Real.sqrt (2 * Real.pi * Δ) := Real.sqrt_pos.mpr (by positivity)
  have hB : 0 < Real.sqrt (2 * Real.pi * s) := Real.sqrt_pos.mpr (by positivity)
  have hD : 0 < Real.sqrt (2 * Real.pi * (Δ + s)) :=
    Real.sqrt_pos.mpr (by positivity)
  -- Durations differing by the fixed gap have a bounded prefactor ratio.
  have hroot : Real.sqrt (2 * Real.pi * (Δ + s)) ≤
      2 * Real.sqrt (2 * Real.pi * s) := by
    have hsqB := Real.sq_sqrt (show 0 ≤ 2 * Real.pi * s by positivity)
    have hsqD := Real.sq_sqrt (show 0 ≤ 2 * Real.pi * (Δ + s) by positivity)
    nlinarith [Real.pi_pos]
  have hpref : (Real.sqrt (2 * Real.pi * Δ))⁻¹ *
      (Real.sqrt (2 * Real.pi * s))⁻¹ * Real.sqrt (2 * Real.pi * (Δ + s)) ≤
      2 / Real.sqrt (2 * Real.pi * Δ) := by
    apply (le_div_iff₀ hA).mpr
    field_simp
    exact hroot
  have hexp : Real.exp (-((y - u) ^ 2) / (2 * s)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
  rw [GreensCDRP.HeatKernel.heat_eq_of_pos hΔ,
    GreensCDRP.HeatKernel.heat_eq_of_pos hs,
    GreensCDRP.HeatKernel.heat_eq_of_pos hsum]
  have hid : -(u - v) ^ 2 / (2 * Δ) = -(1 / (2 * Δ)) * (u - v) ^ 2 := by ring
  rw [hid]
  have hden : (Real.exp (-((y - v) ^ 2) / (2 * (Δ + s))))⁻¹ =
      Real.exp ((y - v) ^ 2 / (2 * (Δ + s))) := by
    rw [← Real.exp_neg]
    congr 1
    ring
  rw [div_eq_mul_inv, mul_inv_rev, inv_inv, hden]
  calc
    _ = ((Real.sqrt (2 * Real.pi * Δ))⁻¹ *
        (Real.sqrt (2 * Real.pi * s))⁻¹ * Real.sqrt (2 * Real.pi * (Δ + s))) *
        Real.exp ((y - v) ^ 2 / (2 * (Δ + s))) *
        Real.exp (-(1 / (2 * Δ)) * (u - v) ^ 2) *
        Real.exp (-((y - u) ^ 2) / (2 * s)) := by ring
    _ ≤ (2 / Real.sqrt (2 * Real.pi * Δ)) *
        Real.exp ((y - v) ^ 2 / (2 * (Δ + s))) *
        Real.exp (-(1 / (2 * Δ)) * (u - v) ^ 2) * 1 := by
      gcongr
    _ = _ := mul_one _

/-- The heat bridge exterior integral retains fixed-gap Gaussian decay.
Source label: `source-time-plan.md`, deterministic Gaussian tail step; uses
`heat_bridge_pointwise_gaussian_bound` and `heat_bridge_gaussian_tail`. -/
theorem heat_bridge_exterior_integral_bound (Δ s v y R : ℝ)
    (hΔ : 0 < Δ) (hΔs : Δ ≤ s) (hR : 0 ≤ R)
    (E : Set ℝ) (hE : MeasurableSet E) (hfar : ∀ u ∈ E, R ≤ |u - v|) :
    IntegrableOn (fun u : ℝ => GreensCDRP.heat Δ (u - v) *
      GreensCDRP.heat s (y - u) / GreensCDRP.heat (Δ + s) (y - v)) E ∧
    (∫ u in E, GreensCDRP.heat Δ (u - v) * GreensCDRP.heat s (y - u) /
      GreensCDRP.heat (Δ + s) (y - v)) ≤
      ((2 / Real.sqrt (2 * Real.pi * Δ)) *
        Real.sqrt (Real.pi / ((1 / (2 * Δ)) / 2))) *
      Real.exp ((y - v) ^ 2 / (2 * (Δ + s)) - ((1 / (2 * Δ)) / 2) * R ^ 2) := by
  have hs : 0 < s := hΔ.trans_le hΔs
  have hi := heat_bridge_ratio_integrableOn Δ s v y hΔ hs E
  have ha : 0 < 1 / (2 * Δ) := by positivity
  obtain ⟨hj, htail⟩ := heat_bridge_gaussian_tail (1 / (2 * Δ)) v R ha hR E hE hfar
  let A := (2 / Real.sqrt (2 * Real.pi * Δ)) *
    Real.exp ((y - v) ^ 2 / (2 * (Δ + s)))
  have hA : 0 ≤ A := by dsimp [A]; positivity
  refine ⟨hi, ?_⟩
  -- Integrate the pointwise bound and then retain half the Gaussian exponent.
  calc
    _ ≤ ∫ u in E, A * Real.exp (-(1 / (2 * Δ)) * (u - v) ^ 2) :=
      setIntegral_mono_on hi (hj.const_mul A) hE
        (fun u _ => heat_bridge_pointwise_gaussian_bound Δ s v y u hΔ hΔs)
    _ = A * ∫ u in E, Real.exp (-(1 / (2 * Δ)) * (u - v) ^ 2) :=
      integral_const_mul _ _
    _ ≤ A * (Real.exp (-((1 / (2 * Δ)) / 2) * R ^ 2) *
        Real.sqrt (Real.pi / ((1 / (2 * Δ)) / 2))) := mul_le_mul_of_nonneg_left htail hA
    _ = _ := by
      dsimp [A]
      rw [Real.exp_sub]
      simp only [div_eq_mul_inv, ← Real.exp_neg, neg_mul]
      ring

/-- Deterministic Gaussian tail step of `source-time-plan.md`: the actual
positive-duration heat bridge has a quadratic exterior tail, with constants
depending only on the fixed data. Endpoints of the open band are included. -/
theorem heat_bridge_exterior_quadratic_bound
    (Δ b t y ℓ p h : ℝ) (N : ℕ) (hΔ : 0 < Δ)
    (hℓp : ℓ < p) (hph : p < h) (ht : -((N : ℝ) + 1) < t) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ᶠ n : ℕ in Filter.atTop,
        let L := (n : ℝ) + (N : ℝ) + 1
        let d := -L
        let a := d - Δ
        let v := p * L + b
        let E := (Set.Ioo (ℓ * L) (h * L))ᶜ
        let F := fun u : ℝ => GreensCDRP.heat Δ (u - v) *
          GreensCDRP.heat (t - d) (y - u) /
          GreensCDRP.heat (t - a) (y - v)
        IntegrableOn F E ∧ (∫ u in E, F u) ≤ C * Real.exp (-c * L ^ 2) := by
  let g := min (p - ℓ) (h - p)
  let q := (1 / (2 * Δ)) / 2
  let c := q * (g / 2) ^ 2 / 2
  let K := (|y - b| + |p|) ^ 2
  let C := (2 / Real.sqrt (2 * Real.pi * Δ)) * Real.sqrt (Real.pi / q)
  have hg : 0 < g := lt_min (sub_pos.mpr hℓp) (sub_pos.mpr hph)
  have hq : 0 < q := by dsimp [q]; positivity
  have hc : 0 < c := by dsimp [c]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨c, C, hc, hC, ?_⟩
  have hlim : Filter.Tendsto (fun n : ℕ => (n : ℝ) + (N : ℝ) + 1)
      Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_add_const_right _ 1
      (Filter.tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  -- Choose a common threshold for distance, durations, and quadratic absorption.
  filter_upwards [hlim.eventually (Filter.eventually_ge_atTop (1 : ℝ)),
    hlim.eventually (Filter.eventually_ge_atTop (2 * |b| / g)),
    hlim.eventually (Filter.eventually_ge_atTop (Δ - t)),
    hlim.eventually (Filter.eventually_ge_atTop (2 * |t|)),
    hlim.eventually (Filter.eventually_ge_atTop (K / c))] with n hL hLb hLs hLt hLK
  let L := (n : ℝ) + (N : ℝ) + 1
  change 1 ≤ L at hL
  change 2 * |b| / g ≤ L at hLb
  change Δ - t ≤ L at hLs
  change 2 * |t| ≤ L at hLt
  change K / c ≤ L at hLK
  have hLpos : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hs : 0 < t + L := by
    have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    dsimp [L]
    linarith
  have hΔs : Δ ≤ t + L := by linarith
  have hden : 0 < GreensCDRP.heat (Δ + (t + L)) (y - (p * L + b)) :=
    GreensCDRP.HeatKernel.heat_pos (add_pos hΔ hs) _
  have hfar : ∀ u ∈ (Set.Ioo (ℓ * L) (h * L))ᶜ,
      (g / 2) * L ≤ |u - (p * L + b)| := by
    intro u hu
    have hd := (heat_bridge_exterior_distance ℓ p h b L u hℓp hph hLpos.le hu).2
    have hb := (div_le_iff₀ hg).mp hLb
    change g * L ≤ |u - (p * L + b)| + |b| at hd
    nlinarith
  obtain ⟨hi, hb⟩ := heat_bridge_exterior_integral_bound Δ (t + L) (p * L + b) y
    ((g / 2) * L) hΔ hΔs (by positivity) _ measurableSet_Ioo.compl hfar
  -- The inverse denominator exponent grows at most linearly in L.
  have hlin : (y - (p * L + b)) ^ 2 / (2 * (Δ + (t + L))) ≤ K * L := by
    have habs : |y - (p * L + b)| ≤ (|y - b| + |p|) * L := by
      calc
        _ = |(y - b) + -(p * L)| := by congr 1; ring
        _ ≤ |y - b| + |-(p * L)| := abs_add_le _ _
        _ = |y - b| + |p| * L := by rw [abs_neg, abs_mul, abs_of_pos hLpos]
        _ ≤ (|y - b| + |p|) * L := by nlinarith [abs_nonneg (y - b)]
    have hsq : (y - (p * L + b)) ^ 2 ≤ K * L ^ 2 := by
      dsimp [K]
      have hh := (sq_le_sq₀ (abs_nonneg (y - (p * L + b)))
        (show 0 ≤ (|y - b| + |p|) * L by positivity)).mpr habs
      simpa only [sq_abs, mul_pow] using hh
    have hduration : L ≤ 2 * (Δ + (t + L)) := by
      have htbound := neg_le_abs t
      linarith
    apply (div_le_iff₀ (by positivity : 0 < 2 * (Δ + (t + L)))).mpr
    have hK : 0 ≤ K := sq_nonneg _
    have hmul := mul_le_mul_of_nonneg_left hduration (mul_nonneg hK hLpos.le)
    nlinarith
  -- Half the remaining quadratic decay absorbs the linear exponent.
  have habsorb : (y - (p * L + b)) ^ 2 / (2 * (Δ + (t + L))) -
      q * ((g / 2) * L) ^ 2 ≤ -c * L ^ 2 := by
    have hKc := (div_le_iff₀ hc).mp hLK
    have hm := mul_le_mul_of_nonneg_right hKc hLpos.le
    have hid : q * ((g / 2) * L) ^ 2 = 2 * c * L ^ 2 := by dsimp [c]; ring
    rw [hid]
    nlinarith
  have hbound : (∫ u in (Set.Ioo (ℓ * L) (h * L))ᶜ,
      GreensCDRP.heat Δ (u - (p * L + b)) * GreensCDRP.heat (t + L) (y - u) /
        GreensCDRP.heat (Δ + (t + L)) (y - (p * L + b))) ≤
      C * Real.exp (-c * L ^ 2) := by
    exact hb.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr habsorb) hC.le)
  have htime : t - (-L - Δ) = Δ + (t + L) := by ring
  have htime' : t - (-((n : ℝ) + (N : ℝ) + 1) - Δ) =
      Δ + (t + ((n : ℝ) + (N : ℝ) + 1)) := htime
  dsimp only
  simpa only [L, sub_neg_eq_add, htime'] using And.intro hi hbound

end KPZErgodicity

end
