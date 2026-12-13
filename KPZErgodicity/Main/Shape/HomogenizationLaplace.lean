module
public import KPZErgodicity.Frozen.Main.Homogenization.HopfLaxReadout
public import GaussianAnalysis.Estimates.QuadraticLaplace

@[expose] public section

namespace KPZErgodicity

open Set MeasureTheory

/-- The bounded potential has one absolute bound, as used in `cor:StHom`. -/
theorem homogenizationPotential_exists_abs_le (U : HomogenizationPotential) :
    ∃ B : ℝ, 0 < B ∧ ∀ z : ℝ, |U.1 z| ≤ B := by
  -- Apply boundedness of the range to every evaluation.
  obtain ⟨B, hB, hbound⟩ := U.2.2.exists_pos_norm_le
  refine ⟨B, hB, ?_⟩
  intro z
  simpa only [Real.norm_eq_abs] using hbound (U.1 z) ⟨z, rfl⟩

/-- The Hopf–Lax infimum is bounded by the potential bounds in `cor:StHom`. -/
theorem homogenization_hopfLax_bounds (U : HomogenizationPotential)
    (t : Set.Ioi (0 : ℝ)) (B : ℝ) (hB : ∀ z : ℝ, |U.1 z| ≤ B) (x : ℝ) :
    -B ≤ hopfLaxReadout U t x - t.1 / 24 ∧
      hopfLaxReadout U t x - t.1 / 24 ≤ B := by
  -- The quadratic cost is nonnegative, so the potential bounds the infimum below.
  have hden : 0 < 2 * t.1 := mul_pos (by norm_num) t.2
  have hlower : ∀ z : ℝ, -B ≤ (x - z) ^ 2 / (2 * t.1) + U.1 z := by
    intro z
    have hq : 0 ≤ (x - z) ^ 2 / (2 * t.1) := div_nonneg (sq_nonneg _) hden.le
    have hu := (abs_le.mp (hB z)).1
    linarith
  have hbdd : BddBelow (Set.range fun z : ℝ => (x - z) ^ 2 / (2 * t.1) + U.1 z) :=
    ⟨-B, by rintro _ ⟨z, rfl⟩; exact hlower z⟩
  have hlow : -B ≤ ⨅ z : ℝ, (x - z) ^ 2 / (2 * t.1) + U.1 z :=
    le_ciInf hlower
  -- Evaluation at z = x gives the uniform upper bound.
  have hup : (⨅ z : ℝ, (x - z) ^ 2 / (2 * t.1) + U.1 z) ≤ U.1 x := by
    simpa only [sub_self, zero_pow (by decide : 2 ≠ 0), zero_div, zero_add] using
      (ciInf_le hbdd x)
  have hu := (abs_le.mp (hB x)).2
  unfold hopfLaxReadout
  constructor
  · linarith
  · linarith

/-- The perturbed exponent has a uniform Gaussian envelope on a bounded
terminal interval, as required by the tail repair KE11 for `cor:StHom`. -/
theorem homogenization_perturbed_gaussian_bound (U : HomogenizationPotential)
    (t : Set.Ioi (0 : ℝ)) (B C eta x z : ℝ)
    (hB : ∀ z : ℝ, |U.1 z| ≤ B) (hx : |x| ≤ C)
    (heta : eta ≤ 1 / (8 * t.1)) :
    -((x - z) ^ 2 / (2 * t.1) + U.1 z) + eta * (1 + z ^ 2) ≤
      B + C ^ 2 / (2 * t.1) + 1 / (8 * t.1) - z ^ 2 / (8 * t.1) := by
  -- Reserve half of the quadratic cost for the source-variable Gaussian.
  have ht : 0 < t.1 := t.2
  have hden : 0 < 2 * t.1 := by positivity
  have hsq : z ^ 2 / 2 - x ^ 2 ≤ (x - z) ^ 2 := by
    nlinarith [sq_nonneg (z - 2 * x)]
  have hdiv := div_le_div_of_nonneg_right hsq hden.le
  have hx2 : x ^ 2 ≤ C ^ 2 := by
    nlinarith [sq_abs x, abs_nonneg x, sq_nonneg (C - |x|)]
  have hxdiv := div_le_div_of_nonneg_right hx2 hden.le
  have hpert := mul_le_mul_of_nonneg_right heta (show 0 ≤ 1 + z ^ 2 by positivity)
  have hu := (abs_le.mp (hB z)).1
  have hident : (z ^ 2 / 2 - x ^ 2) / (2 * t.1) =
      z ^ 2 / (4 * t.1) - x ^ 2 / (2 * t.1) := by
    field_simp
    ring
  have hident' : (1 / (8 * t.1)) * (1 + z ^ 2) =
      1 / (8 * t.1) + z ^ 2 / (8 * t.1) := by ring
  rw [hident] at hdiv
  rw [hident'] at hpert
  have hrel : z ^ 2 / (4 * t.1) = 2 * (z ^ 2 / (8 * t.1)) := by ring
  linarith

/-- A measurable exponent with the KE11 quadratic error has an integrable
exponential for each positive scale and bounded terminal point (`cor:StHom`). -/
theorem integrable_exp_of_homogenization_error (U : HomogenizationPotential)
    (t : Set.Ioi (0 : ℝ)) (B C eta x a : ℝ) (F : ℝ → ℝ)
    (hB : ∀ z : ℝ, |U.1 z| ≤ B) (hx : |x| ≤ C)
    (heta : eta ≤ 1 / (8 * t.1)) (ha : 0 < a) (hF : Measurable F)
    (herr : ∀ z : ℝ, |F z - (-((x - z) ^ 2 / (2 * t.1) + U.1 z))| ≤
      eta * (1 + z ^ 2)) :
    Integrable (fun z : ℝ => Real.exp (a * F z)) := by
  -- The perturbed exponent is dominated by a constant times a Gaussian.
  have hgauss : Integrable (fun z : ℝ =>
      Real.exp (a * (B + C ^ 2 / (2 * t.1) + 1 / (8 * t.1))) *
        Real.exp (-(a / (8 * t.1)) * z ^ 2)) :=
    (integrable_exp_neg_mul_sq (div_pos ha (mul_pos (by norm_num) t.2))).const_mul _
  apply hgauss.mono' ((Real.continuous_exp.measurable.comp
    (measurable_const.mul hF)).aestronglyMeasurable)
  filter_upwards with z
  change ‖Real.exp (a * F z)‖ ≤ _
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have he := (abs_le.mp (herr z)).2
  have hg := homogenization_perturbed_gaussian_bound U t B C eta x z hB hx heta
  have hm := mul_le_mul_of_nonneg_left (show F z ≤
    B + C ^ 2 / (2 * t.1) + 1 / (8 * t.1) - z ^ 2 / (8 * t.1) by linarith) ha.le
  have hid : a * (B + C ^ 2 / (2 * t.1) + 1 / (8 * t.1) - z ^ 2 / (8 * t.1)) =
      a * (B + C ^ 2 / (2 * t.1) + 1 / (8 * t.1)) +
        -(a / (8 * t.1)) * z ^ 2 := by ring
  linarith

/-- The target exponent is bounded by the Hopf–Lax supremum (`cor:StHom`). -/
theorem homogenization_exponent_le (U : HomogenizationPotential)
    (t : Set.Ioi (0 : ℝ)) (x z : ℝ) :
    -((x - z) ^ 2 / (2 * t.1) + U.1 z) ≤
      t.1 / 24 - hopfLaxReadout U t x := by
  -- Boundedness of the potential gives a lower bound for the infimum.
  obtain ⟨B, _, hB⟩ := homogenizationPotential_exists_abs_le U
  have hbdd : BddBelow (Set.range fun z : ℝ => (x - z) ^ 2 / (2 * t.1) + U.1 z) := by
    refine ⟨-B, ?_⟩
    rintro _ ⟨y, rfl⟩
    have hq : 0 ≤ (x - y) ^ 2 / (2 * t.1) :=
      div_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) t.2.le)
    have hu := (abs_le.mp (hB y)).1
    linarith
  have hi := ciInf_le hbdd z
  unfold hopfLaxReadout
  linarith

/-- The target exponent has approximate maximizers (`cor:StHom`). -/
theorem homogenization_exists_near_optimizer (U : HomogenizationPotential)
    (t : Set.Ioi (0 : ℝ)) (x δ : ℝ) (hδ : 0 < δ) :
    ∃ z : ℝ, t.1 / 24 - hopfLaxReadout U t x - δ <
      -((x - z) ^ 2 / (2 * t.1) + U.1 z) := by
  -- Approximate the defining infimum from above.
  have hlt : (⨅ z : ℝ, (x - z) ^ 2 / (2 * t.1) + U.1 z) <
      (⨅ z : ℝ, (x - z) ^ 2 / (2 * t.1) + U.1 z) + δ := by linarith
  obtain ⟨z, hz⟩ := exists_lt_of_ciInf_lt hlt
  refine ⟨z, ?_⟩
  unfold hopfLaxReadout
  linarith

/-- A common Gaussian tail lies below the target supremum for every terminal
point in the bounded interval, as in the KE11 repair of `cor:StHom`. -/
theorem homogenization_exists_gaussian_tail (U : HomogenizationPotential)
    (t : Set.Ioi (0 : ℝ)) (C : ℝ) :
    ∃ R : ℝ, 0 < R ∧ ∀ (eta x z : ℝ), eta ≤ 1 / (8 * t.1) →
      |x| ≤ C → R ≤ |z| →
      -((x - z) ^ 2 / (2 * t.1) + U.1 z) + eta * (1 + z ^ 2) ≤
        (t.1 / 24 - hopfLaxReadout U t x) - 1 - z ^ 2 / (16 * t.1) := by
  -- The quadratic term eventually dominates the fixed envelope and the
  -- uniform upper bound on the Hopf–Lax infimum.
  obtain ⟨B, _, hB⟩ := homogenizationPotential_exists_abs_le U
  let A : ℝ := 2 * B + C ^ 2 / (2 * t.1) + 1 / (8 * t.1) + 1
  obtain ⟨n, hn⟩ := exists_nat_gt (max (1 : ℝ) (16 * t.1 * A))
  have hn1 : (1 : ℝ) < n := lt_of_le_of_lt (le_max_left _ _) hn
  have hnA : 16 * t.1 * A < n := lt_of_le_of_lt (le_max_right _ _) hn
  refine ⟨n, by linarith, ?_⟩
  intro eta x z heta hx hz
  have hz2 : (n : ℝ) ≤ z ^ 2 := by
    nlinarith [sq_abs z, abs_nonneg z, sq_nonneg (|z| - 1)]
  have ht : 0 < 16 * t.1 := mul_pos (by norm_num) t.2
  have hlarge : A ≤ z ^ 2 / (16 * t.1) := by
    apply (le_div_iff₀ ht).2
    nlinarith
  have hg := homogenization_perturbed_gaussian_bound U t B C eta x z hB hx heta
  have hm := (homogenization_hopfLax_bounds U t B hB x).2
  have hrel : z ^ 2 / (8 * t.1) = 2 * (z ^ 2 / (16 * t.1)) := by ring
  dsimp [A] at hlarge
  linarith

/-- One compact window contains a near optimizer for every terminal point in
the bounded interval (`cor:StHom`, KE11). -/
theorem homogenization_exists_common_near_optimizers (U : HomogenizationPotential)
    (t : Set.Ioi (0 : ℝ)) (C δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ R : ℝ, 0 < R ∧ ∀ x : ℝ, |x| ≤ C → ∃ z : ℝ, |z| ≤ R ∧
      t.1 / 24 - hopfLaxReadout U t x - δ <
        -((x - z) ^ 2 / (2 * t.1) + U.1 z) := by
  -- The Gaussian tail excludes every point within δ of the supremum.
  obtain ⟨R, hR, htail⟩ := homogenization_exists_gaussian_tail U t C
  refine ⟨R, hR, ?_⟩
  intro x hx
  obtain ⟨z, hz⟩ := homogenization_exists_near_optimizer U t x δ hδ
  refine ⟨z, ?_, hz⟩
  by_contra h
  have hzR : R ≤ |z| := le_of_lt (lt_of_not_ge h)
  have ht := htail 0 x z (le_of_lt (div_pos (by norm_num) (mul_pos (by norm_num) t.2))) hx hzR
  have hq : 0 ≤ z ^ 2 / (16 * t.1) :=
    div_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) t.2.le)
  linarith

/-- On a bounded source window the target exponent has one continuity radius
for all terminal points, as used in `cor:StHom`. -/
theorem homogenization_exponent_uniform_radius (U : HomogenizationPotential)
    (t : Set.Ioi (0 : ℝ)) (C R δ : ℝ) (hδ : 0 < δ) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ∀ x z w : ℝ, |x| ≤ C → |z| ≤ R →
      |w - z| ≤ r →
      |(-((x - w) ^ 2 / (2 * t.1) + U.1 w)) -
        (-((x - z) ^ 2 / (2 * t.1) + U.1 z))| < δ := by
  -- Uniform continuity on the product of the two compact intervals gives a
  -- radius that does not depend on the terminal point or optimizer.
  let K : Set (ℝ × ℝ) := Icc (-C) C ×ˢ Icc (-(R + 1)) (R + 1)
  let f : ℝ × ℝ → ℝ := fun p => -((p.1 - p.2) ^ 2 / (2 * t.1) + U.1 p.2)
  have hc : Continuous f := by
    dsimp [f]
    fun_prop
  have hk : IsCompact K := isCompact_Icc.prod isCompact_Icc
  obtain ⟨s, hs, hcont⟩ := Metric.uniformContinuousOn_iff.mp
    (hk.uniformContinuousOn_of_continuous hc.continuousOn) δ hδ
  refine ⟨min 1 (s / 2), lt_min (by norm_num) (by positivity), min_le_left _ _, ?_⟩
  intro x z w hx hz hw
  have hr : min 1 (s / 2) ≤ 1 := min_le_left _ _
  have hws : |w - z| < s := by
    have := min_le_right (1 : ℝ) (s / 2)
    linarith
  have hw1 : |w - z| ≤ 1 := hw.trans hr
  have hwR : |w| ≤ R + 1 := by
    have ht := abs_add_le (w - z) z
    have hid : w - z + z = w := by ring
    rw [hid] at ht
    linarith
  have hzR : |z| ≤ R + 1 := by linarith
  have hxK : x ∈ Icc (-C) C := abs_le.mp hx
  have hzK : z ∈ Icc (-(R + 1)) (R + 1) := abs_le.mp hzR
  have hwK : w ∈ Icc (-(R + 1)) (R + 1) := abs_le.mp hwR
  have hdist : dist (x, w) (x, z) < s := by
    simpa only [dist_prod_same_left, Real.dist_eq] using hws
  have h := hcont (x, w) ⟨hxK, hwK⟩ (x, z) ⟨hxK, hzK⟩ hdist
  simpa only [Real.dist_eq, f] using h

/-- A uniform-radius interval around a near optimizer stays near the target
supremum for every bounded terminal point (`cor:StHom`, KE11). -/
theorem homogenization_exists_uniform_near_optimizer_interval
    (U : HomogenizationPotential) (t : Set.Ioi (0 : ℝ)) (C δ : ℝ)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ R r : ℝ, 0 < R ∧ 0 < r ∧ r ≤ 1 ∧
      ∀ x : ℝ, |x| ≤ C → ∃ z : ℝ, |z| ≤ R ∧ ∀ w : ℝ, |w - z| ≤ r →
        t.1 / 24 - hopfLaxReadout U t x - 2 * δ <
          -((x - w) ^ 2 / (2 * t.1) + U.1 w) := by
  -- First choose a common compact window, then a common continuity radius.
  obtain ⟨R, hR, hopt⟩ := homogenization_exists_common_near_optimizers U t C δ hδ hδ1
  obtain ⟨r, hr, hr1, hcont⟩ := homogenization_exponent_uniform_radius U t C R δ hδ
  refine ⟨R, r, hR, hr, hr1, ?_⟩
  intro x hx
  obtain ⟨z, hz, hnear⟩ := hopt x hx
  refine ⟨z, hz, ?_⟩
  intro w hw
  have hd := (abs_lt.mp (hcont x z w hx hz hw)).1
  linarith

/-- The lower perturbed exponent has a common positive-radius interval near
the supremum for each bounded terminal point (`cor:StHom`, KE11). -/
theorem homogenization_exists_uniform_lower_interval
    (U : HomogenizationPotential) (t : Set.Ioi (0 : ℝ)) (C δ : ℝ)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ eta r : ℝ, 0 < eta ∧ 0 < r ∧ eta ≤ 1 / (8 * t.1) ∧
      ∀ x : ℝ, |x| ≤ C → ∃ z : ℝ, ∀ w : ℝ, |w - z| ≤ r →
        t.1 / 24 - hopfLaxReadout U t x - 3 * δ <
          -((x - w) ^ 2 / (2 * t.1) + U.1 w) - eta * (1 + w ^ 2) := by
  -- Choose the perturbation after the compact optimizer window and radius.
  obtain ⟨R, r, hR, hr, hr1, hnear⟩ :=
    homogenization_exists_uniform_near_optimizer_interval U t C δ hδ hδ1
  let eta : ℝ := min (1 / (8 * t.1)) (δ / (1 + (R + 1) ^ 2))
  have hd : 0 < 1 + (R + 1) ^ 2 := by positivity
  have heta : 0 < eta := lt_min (div_pos (by norm_num) (mul_pos (by norm_num) t.2))
    (div_pos hδ hd)
  refine ⟨eta, r, heta, hr, min_le_left _ _, ?_⟩
  intro x hx
  obtain ⟨z, hz, hopt⟩ := hnear x hx
  refine ⟨z, ?_⟩
  intro w hw
  have hwR : |w| ≤ R + 1 := by
    have ht := abs_add_le (w - z) z
    have hid : w - z + z = w := by ring
    rw [hid] at ht
    linarith
  have hw2 : w ^ 2 ≤ (R + 1) ^ 2 := by
    nlinarith [sq_abs w, abs_nonneg w, sq_nonneg (R + 1 - |w|)]
  have hsmall : eta * (1 + w ^ 2) ≤ δ := by
    calc
      eta * (1 + w ^ 2) ≤ eta * (1 + (R + 1) ^ 2) :=
        mul_le_mul_of_nonneg_left (by linarith) heta.le
      _ ≤ (δ / (1 + (R + 1) ^ 2)) * (1 + (R + 1) ^ 2) :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) hd.le
      _ = δ := div_mul_cancel₀ δ (ne_of_gt hd)
  have h := hopt w hw
  linarith

/-- A positive constant bound on a radius-`r` interval gives a lower bound for
the whole-line integral, the interval step in `cor:StHom`. -/
theorem homogenization_integral_lower_of_interval (f : ℝ → ℝ) (hf : Integrable f)
    (hn : ∀ w : ℝ, 0 ≤ f w) (z r b : ℝ) (hr : 0 < r)
    (hb : ∀ w : ℝ, |w - z| ≤ r → b ≤ f w) :
    (2 * r) * b ≤ ∫ w : ℝ, f w := by
  -- Integrate the constant on the interval and use nonnegativity outside it.
  have hfinite : volume (Icc (z - r) (z + r)) ≠ ⊤ :=
    ne_of_lt (isCompact_Icc.measure_lt_top (μ := volume))
  have hcomp : ∀ w ∈ Icc (z - r) (z + r), b ≤ f w := by
    intro w hw
    apply hb w
    apply abs_le.mpr
    constructor <;> linarith [hw.1, hw.2]
  have hsub := setIntegral_ge_of_const_le_real measurableSet_Icc hfinite hcomp hf.integrableOn
  have hwhole := setIntegral_le_integral (s := Icc (z - r) (z + r)) hf (ae_of_all _ hn)
  have hvol : volume.real (Icc (z - r) (z + r)) = 2 * r := by
    rw [Real.volume_real_Icc_of_le (by linarith : z - r ≤ z + r)]
    ring
  rw [hvol] at hsub
  linarith

/-- A compact constant bound and an integrable Gaussian tail give a
whole-line integral bound, as in the KE11 repair of `cor:StHom`. -/
theorem homogenization_integral_upper_of_compact_gaussian
    (f : ℝ → ℝ) (hf : Integrable f) (R c d k : ℝ)
    (hR : 0 ≤ R) (hd : 0 ≤ d) (hk : 0 < k)
    (hcompact : ∀ z : ℝ, |z| ≤ R → f z ≤ c)
    (htail : ∀ z : ℝ, R < |z| → f z ≤ d * Real.exp (-k * z ^ 2)) :
    Integrable (fun z : ℝ => Real.exp (-k * z ^ 2)) ∧
      (∫ z : ℝ, f z) ≤ (2 * R) * c + d * ∫ z : ℝ, Real.exp (-k * z ^ 2) := by
  -- The compact indicator and the Gaussian supply a single integrable majorant.
  have hgauss := integrable_exp_neg_mul_sq hk
  refine ⟨hgauss, ?_⟩
  let K : Set ℝ := Icc (-R) R
  let g : ℝ → ℝ := fun z => K.indicator (fun _ => c) z + d * Real.exp (-k * z ^ 2)
  have hi : Integrable (K.indicator (fun _ : ℝ => c)) := by
    rw [integrable_indicator_iff measurableSet_Icc]
    exact integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
  have hg : Integrable (fun z : ℝ => d * Real.exp (-k * z ^ 2)) := hgauss.const_mul d
  have hgi : Integrable g := hi.add hg
  have hfg : ∀ z, f z ≤ g z := by
    intro z
    by_cases hz : z ∈ K
    · have h := hcompact z (abs_le.mpr hz)
      dsimp [g]
      rw [Set.indicator_of_mem hz]
      exact h.trans (le_add_of_nonneg_right (mul_nonneg hd (Real.exp_pos _).le))
    · have hz' : R < |z| := lt_of_not_ge (fun h => hz (abs_le.mp h))
      have h := htail z hz'
      dsimp [g]
      rw [Set.indicator_of_notMem hz, zero_add]
      exact h
  -- Integrate the majorant and evaluate the length of the compact interval.
  calc
    (∫ z, f z) ≤ ∫ z, g z := integral_mono hf hgi hfg
    _ = _ := by
      dsimp [g]
      rw [integral_add hi hg, integral_indicator_const c measurableSet_Icc,
        Real.volume_real_Icc_of_le (by linarith : -R ≤ R), integral_const_mul]
      simp only [smul_eq_mul]
      ring

/-- The compact-window and Gaussian estimates give uniform integral
prefactors for the Laplace estimate in `cor:StHom` and KE11. -/
theorem homogenization_uniform_integral_prefactors
    (U : HomogenizationPotential) (t : Set.Ioi (0 : ℝ)) (C δ : ℝ)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ eta L M : ℝ, 0 < eta ∧ 0 < L ∧ 0 < M ∧
      ∀ (a x : ℝ) (F : ℝ → ℝ), 1 ≤ a → |x| ≤ C → Measurable F →
        (∀ z : ℝ, |F z - (-((x - z) ^ 2 / (2 * t.1) + U.1 z))| ≤
          eta * (1 + z ^ 2)) →
        Integrable (fun z : ℝ => Real.exp (a * F z)) ∧
        L * Real.exp (a * (t.1 / 24 - hopfLaxReadout U t x - 3 * δ)) ≤
          (∫ z : ℝ, Real.exp (a * F z)) ∧
        (∫ z : ℝ, Real.exp (a * F z)) ≤
          M * Real.exp (a * (t.1 / 24 - hopfLaxReadout U t x + δ)) := by
  -- Pick one tail window and one lower interval, then shrink the error on the window.
  obtain ⟨R, hR, htail⟩ := homogenization_exists_gaussian_tail U t C
  obtain ⟨eta₀, r, heta₀, hr, heta₀t, hlower⟩ :=
    homogenization_exists_uniform_lower_interval U t C δ hδ hδ1
  let eta : ℝ := min eta₀ (δ / (1 + R ^ 2))
  let k : ℝ := 1 / (16 * t.1)
  let G : ℝ := ∫ z : ℝ, Real.exp (-k * z ^ 2)
  let M : ℝ := 2 * R + G + 1
  have hk : 0 < k := div_pos (by norm_num) (mul_pos (by norm_num) t.2)
  have hd : 0 < 1 + R ^ 2 := by positivity
  have heta : 0 < eta := lt_min heta₀ (div_pos hδ hd)
  have hetat : eta ≤ 1 / (8 * t.1) := (min_le_left _ _).trans heta₀t
  have hG : 0 ≤ G := integral_nonneg (fun z => (Real.exp_pos _).le)
  have hM : 0 < M := by dsimp [M]; linarith
  obtain ⟨B, _, hB⟩ := homogenizationPotential_exists_abs_le U
  refine ⟨eta, 2 * r, M, heta, by positivity, hM, ?_⟩
  intro a x F ha hx hF herr
  have ha0 : 0 < a := lt_of_lt_of_le (by norm_num) ha
  let m : ℝ := t.1 / 24 - hopfLaxReadout U t x
  let f : ℝ → ℝ := fun z => Real.exp (a * F z)
  have hfi : Integrable f :=
    integrable_exp_of_homogenization_error U t B C eta x a F hB hx hetat ha0 hF herr
  -- The near optimizer interval supplies the positive lower prefactor.
  obtain ⟨z₀, hz₀⟩ := hlower x hx
  have hl : ∀ z : ℝ, |z - z₀| ≤ r → Real.exp (a * (m - 3 * δ)) ≤ f z := by
    intro z hz
    apply Real.exp_le_exp.mpr
    have he := (abs_le.mp (herr z)).1
    have hsmall := mul_le_mul_of_nonneg_right (min_le_left eta₀ (δ / (1 + R ^ 2)))
      (show 0 ≤ 1 + z ^ 2 by positivity)
    have hnear := hz₀ z hz
    exact mul_le_mul_of_nonneg_left (by dsimp [m]; linarith) ha0.le
  have hlint := homogenization_integral_lower_of_interval f hfi
    (fun z => (Real.exp_pos _).le) z₀ r _ hr hl
  -- On the compact window the perturbation is at most δ.
  have hc : ∀ z : ℝ, |z| ≤ R → f z ≤ Real.exp (a * (m + δ)) := by
    intro z hz
    have hz2 : z ^ 2 ≤ R ^ 2 := by nlinarith [sq_abs z, abs_nonneg z]
    have hs : eta * (1 + z ^ 2) ≤ δ := by
      calc
        _ ≤ eta * (1 + R ^ 2) := mul_le_mul_of_nonneg_left (by linarith) heta.le
        _ ≤ (δ / (1 + R ^ 2)) * (1 + R ^ 2) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hd.le
        _ = δ := div_mul_cancel₀ δ (ne_of_gt hd)
    have he := (abs_le.mp (herr z)).2
    have hm := homogenization_exponent_le U t x z
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_left (by dsimp [m]; linarith) ha0.le
  -- Outside the window keep a scale-independent Gaussian factor.
  have ht : ∀ z : ℝ, R < |z| → f z ≤
      Real.exp (a * (m + δ)) * Real.exp (-k * z ^ 2) := by
    intro z hz
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have he := (abs_le.mp (herr z)).2
    have ht := htail eta x z hetat hx hz.le
    have hq : 0 ≤ k * z ^ 2 := mul_nonneg hk.le (sq_nonneg _)
    have hscale := mul_nonneg (sub_nonneg.mpr ha) hq
    have had := mul_nonneg ha0.le hδ.le
    have hm : F z ≤ m - 1 - k * z ^ 2 := by
      dsimp [m, k]
      have hident : z ^ 2 / (16 * t.1) = (1 / (16 * t.1)) * z ^ 2 := by ring
      linarith
    have := mul_le_mul_of_nonneg_left hm ha0.le
    nlinarith
  have hu := (homogenization_integral_upper_of_compact_gaussian f hfi R
    (Real.exp (a * (m + δ))) (Real.exp (a * (m + δ))) k
    hR.le (Real.exp_pos _).le hk hc ht).2
  have hu' : (∫ z : ℝ, f z) ≤ M * Real.exp (a * (m + δ)) := by
    dsimp [M, G] at *
    nlinarith [Real.exp_pos (a * (m + δ))]
  exact ⟨hfi, hlint, hu'⟩

/-- The deterministic uniform Laplace estimate for `cor:StHom`, including the
Gaussian tail repair KE11. -/
theorem homogenization_uniform_laplace
    (U : HomogenizationPotential) (t : Set.Ioi (0 : ℝ)) (C : ℝ)
    (F : ℝ → ℝ → ℝ → ℝ) (hF : ∀ a x : ℝ, Measurable (F a x))
    (herr : ∀ eta : ℝ, 0 < eta → ∀ᶠ a : ℝ in Filter.atTop,
      ∀ x : ℝ, |x| ≤ C → ∀ z : ℝ,
        |F a x z - (-((x - z) ^ 2 / (2 * t.1) + U.1 z))| ≤ eta * (1 + z ^ 2)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ a : ℝ in Filter.atTop, ∀ x : ℝ, |x| ≤ C →
      Integrable (fun z : ℝ => Real.exp (a * F a x z)) ∧
      0 < (∫ z : ℝ, Real.exp (a * F a x z)) ∧
      |Real.log (∫ z : ℝ, Real.exp (a * F a x z)) / a -
        (t.1 / 24 - hopfLaxReadout U t x)| ≤ ε := by
  intro ε hε
  -- Reserve a fixed fraction of the error for each logarithmic prefactor.
  let δ : ℝ := min 1 (ε / 5)
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδε : 5 * δ ≤ ε := by
    have h := min_le_right (1 : ℝ) (ε / 5)
    linarith
  obtain ⟨eta, L, M, heta, hL, hM, hbounds⟩ :=
    homogenization_uniform_integral_prefactors U t C δ hδ hδ1
  let A : ℝ := max 1 (max (|Real.log M| / δ) (|Real.log L| / δ))
  have hevent : ∀ᶠ a : ℝ in Filter.atTop, A ≤ a := Filter.eventually_ge_atTop A
  filter_upwards [herr eta heta, hevent] with a haerr haA
  intro x hx
  have ha1 : 1 ≤ a := (le_max_left _ _).trans haA
  have ha : 0 < a := lt_of_lt_of_le (by norm_num) ha1
  have haM : |Real.log M| / δ ≤ a :=
    (le_max_left _ _).trans ((le_max_right _ _).trans haA)
  have haL : |Real.log L| / δ ≤ a :=
    (le_max_right _ _).trans ((le_max_right _ _).trans haA)
  have hlogM : Real.log M ≤ a * δ := by
    have h := (div_le_iff₀ hδ).mp haM
    linarith [le_abs_self (Real.log M)]
  have hlogL : -a * δ ≤ Real.log L := by
    have h := (div_le_iff₀ hδ).mp haL
    linarith [neg_abs_le (Real.log L)]
  obtain ⟨hfi, hl, hu⟩ := hbounds a x (F a x) ha1 hx (hF a x) (haerr x hx)
  let I : ℝ := ∫ z : ℝ, Real.exp (a * F a x z)
  let m : ℝ := t.1 / 24 - hopfLaxReadout U t x
  have hI : 0 < I := lt_of_lt_of_le (mul_pos hL (Real.exp_pos _)) hl
  -- Logarithm monotonicity transfers both integral bounds, and the logarithms
  -- of the fixed prefactors are at most a * δ in absolute value.
  have hll : Real.log L + a * (m - 3 * δ) ≤ Real.log I := by
    have h := Real.log_le_log (mul_pos hL (Real.exp_pos _)) hl
    rw [Real.log_mul (ne_of_gt hL) (ne_of_gt (Real.exp_pos _)), Real.log_exp] at h
    exact h
  have hlu : Real.log I ≤ Real.log M + a * (m + δ) := by
    have h := Real.log_le_log hI hu
    rw [Real.log_mul (ne_of_gt hM) (ne_of_gt (Real.exp_pos _)), Real.log_exp] at h
    exact h
  have hlo : m - 4 * δ ≤ Real.log I / a := by
    apply (le_div_iff₀ ha).2
    nlinarith
  have hhi : Real.log I / a ≤ m + 2 * δ := by
    apply (div_le_iff₀ ha).2
    nlinarith
  refine ⟨hfi, hI, ?_⟩
  change |Real.log I / a - m| ≤ ε
  apply abs_le.mpr
  constructor <;> linarith

end KPZErgodicity
