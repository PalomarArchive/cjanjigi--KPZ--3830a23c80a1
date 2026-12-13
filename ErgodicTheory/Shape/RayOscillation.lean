module

public import ErgodicTheory.Shape.InterpolationGradient
public import ErgodicTheory.Shape.RadialKernel
public import Mathlib.MeasureTheory.Integral.DivergenceTheorem

/-! Piecewise FTC on rays and polar integration for the independent lattice input to `lm:Bus54`. -/

@[expose] public section

open MeasureTheory Filter Set Metric
open scoped ENNReal Topology Pointwise

noncomputable section

namespace ErgodicTheory.Shape

/-- Integrating the displacement of a continuous interpolant over a ball is legitimate;
independent lattice input to `lm:Bus54`. -/
theorem integrableOn_interp_oscillation {d : ℕ} (g : Lattice d → ℝ)
    (x : Point d) (r : ℝ) :
    IntegrableOn (fun z => |multilinearInterpolation g x - multilinearInterpolation g z|) (Metric.ball x r) volume := by
  exact ((continuous_const.sub (continuous_interp g)).abs.continuousOn.integrableOn_compact
    (isCompact_closedBall x r)).mono_set Metric.ball_subset_closedBall

/-- The differential applied to a direction is the sum of its coordinate derivatives;
independent lattice input to `lm:Bus54`. -/
theorem fderiv_interp_apply {d : ℕ} (g : Lattice d → ℝ) (x v : Point d)
    (hx : ∀ i, x i ≠ (⌊x i⌋ : ℝ)) :
    fderiv ℝ (multilinearInterpolation g) x v = ∑ i, v i * gradient g x i := by
  classical
  have hv : v = ∑ i, v i • Pi.single i (1 : ℝ) := by
    ext j
    simp [Pi.single_apply]
  conv_lhs => rw [hv]
  simp only [map_sum, map_smul, fderiv_interp g x hx, smul_eq_mul]

/-- In the product norm the directional derivative is bounded by the dimension times
the two vector norms; independent lattice input to `lm:Bus54`. -/
theorem abs_gradient_pairing_le {d : ℕ} (v w : Point d) :
    |∑ i, v i * w i| ≤ (d : ℝ) * ‖v‖ * ‖w‖ := by
  calc
    |∑ i, v i * w i| ≤ ∑ i, |v i * w i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin d, ‖v‖ * ‖w‖ := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul, ← Real.norm_eq_abs, ← Real.norm_eq_abs]
      exact mul_le_mul (norm_le_pi_norm v i) (norm_le_pi_norm w i)
        (norm_nonneg _) (norm_nonneg _)
    _ = (d : ℝ) * ‖v‖ * ‖w‖ := by simp [mul_assoc]

/-- The gradient along a bounded segment is integrable; independent lattice input to `lm:Bus54`. -/
theorem intervalIntegrable_gradient_ray {d : ℕ} (g : Lattice d → ℝ)
    (x v : Point d) (a b : ℝ) :
    IntervalIntegrable (fun t : ℝ => ‖gradient g (x + t • v)‖) volume a b := by
  have hc : Continuous (fun t : ℝ => x + t • v) := by fun_prop
  obtain ⟨C, _, hC⟩ := gradient_boundedOn_compact g
    ((isCompact_uIcc : IsCompact (uIcc a b)).image hc)
  have hconst : IntegrableOn (fun _ : ℝ => C) (uIcc a b) volume :=
    integrableOn_const (isCompact_uIcc.measure_ne_top)
  apply IntegrableOn.intervalIntegrable
  apply hconst.mono'
    (((measurable_gradient g).comp hc.measurable).norm.aestronglyMeasurable)
  filter_upwards [ae_restrict_mem measurableSet_uIcc] with t ht
  rw [norm_norm]
  exact hC _ (mem_image_of_mem _ ht)

/-- A bounded segment with no zero direction coordinate crosses only finitely many
lattice faces; independent lattice input to `lm:Bus54`. -/
theorem finite_ray_faces {d : ℕ} (x v : Point d) (hv : ∀ i, v i ≠ 0) (a b : ℝ) :
    {t ∈ Icc a b | ∃ i, x i + t * v i = (⌊x i + t * v i⌋ : ℝ)}.Finite := by
  have hc : Continuous (fun t : ℝ => x + t • v) := by fun_prop
  let S : Set (Point d) := (fun t : ℝ => x + t • v) '' Icc a b
  let cubes := fun z : Lattice d =>
    {y : Point d | ∀ i, (z i : ℝ) ≤ y i ∧ y i ≤ (z i : ℝ) + 1}
  have hfinite : {z | (cubes z ∩ S).Nonempty}.Finite :=
    (locallyFinite_lattice_cubes d).finite_nonempty_inter_compact
      ((isCompact_Icc : IsCompact (Icc a b)).image hc)
  have htimes : (⋃ z ∈ {z | (cubes z ∩ S).Nonempty},
      Set.range (fun i : Fin d => ((z i : ℝ) - x i) / v i)).Finite :=
    hfinite.biUnion (fun _ _ => Set.finite_range _)
  apply htimes.subset
  rintro t ⟨ht, i, hi⟩
  let z : Lattice d := fun j => ⌊x j + t * v j⌋
  have hz : (cubes z ∩ S).Nonempty := by
    refine ⟨x + t • v, ?_, ⟨t, ht, rfl⟩⟩
    intro j
    exact ⟨Int.floor_le _, (Int.lt_floor_add_one _).le⟩
  apply mem_iUnion.mpr
  refine ⟨z, mem_iUnion.mpr ⟨hz, ⟨i, ?_⟩⟩⟩
  apply (div_eq_iff (hv i)).mpr
  change (⌊x i + t * v i⌋ : ℝ) - x i = t * v i
  linarith only [hi]

/-- The piecewise fundamental theorem of calculus along a ray, with the lattice-face
parameters excluded; independent lattice input to `lm:Bus54`. -/
theorem interp_sub_eq_integral_ray {d : ℕ} (g : Lattice d → ℝ)
    (x v : Point d) (hv : ∀ i, v i ≠ 0) (r : ℝ) (hr : 0 ≤ r) :
    IntervalIntegrable (fun t : ℝ => ∑ i, v i * gradient g (x + t • v) i) volume 0 r ∧
    multilinearInterpolation g (x + r • v) - multilinearInterpolation g x =
      ∫ t in (0 : ℝ)..r, ∑ i, v i * gradient g (x + t • v) i := by
  have hc : Continuous (fun t : ℝ => x + t • v) := by fun_prop
  have hm : Measurable (fun t : ℝ => ∑ i, v i * gradient g (x + t • v) i) := by
    apply Finset.measurable_sum
    intro i _
    exact (((measurable_pi_apply i).comp (measurable_gradient g)).comp
      hc.measurable).const_mul _
  have hi : IntervalIntegrable
      (fun t : ℝ => ∑ i, v i * gradient g (x + t • v) i) volume 0 r := by
    apply ((intervalIntegrable_gradient_ray g x v 0 r).const_mul
      ((d : ℝ) * ‖v‖)).mono_fun hm.aestronglyMeasurable
    apply Filter.Eventually.of_forall
    intro t
    dsimp only
    simp only [Real.norm_eq_abs]
    rw [abs_of_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg d) (norm_nonneg v))
      (norm_nonneg (gradient g (x + t • v))))]
    exact abs_gradient_pairing_le v _
  refine ⟨hi, ?_⟩
  -- FTC sums the smooth pieces; continuity removes the face boundary terms.
  have hFTC := integral_eq_of_hasDerivAt_off_countable_of_le
    (fun t : ℝ => multilinearInterpolation g (x + t • v))
    (fun t : ℝ => ∑ i, v i * gradient g (x + t • v) i)
    hr (finite_ray_faces x v hv 0 r).countable ((continuous_interp g).comp hc).continuousOn
    (fun t ht => ?_) hi
  · simpa only [zero_smul, add_zero] using hFTC.symm
  · have hx : ∀ i, (x + t • v) i ≠ (⌊(x + t • v) i⌋ : ℝ) := by
      intro i h
      exact ht.2 ⟨⟨ht.1.1.le, ht.1.2.le⟩, i, h⟩
    have hline : HasDerivAt (fun s : ℝ => x + s • v) v t := by
      simpa only [one_smul, id_eq] using ((hasDerivAt_id t).smul_const v).const_add x
    simpa only [Function.comp_def, fderiv_interp_apply g _ v hx] using
      ((differentiableAt_interp g _ hx).hasFDerivAt.comp_hasDerivAt t hline)

/-- The ray displacement is at most the integrated gradient speed;
independent lattice input to `lm:Bus54`. -/
theorem interp_ray_bound {d : ℕ} (g : Lattice d → ℝ)
    (x v : Point d) (hv : ∀ i, v i ≠ 0) (r : ℝ) (hr : 0 ≤ r) :
    IntervalIntegrable (fun t : ℝ => ‖gradient g (x + t • v)‖) volume 0 r ∧
    |multilinearInterpolation g x - multilinearInterpolation g (x + r • v)| ≤
      (d : ℝ) * ‖v‖ * ∫ t in (0 : ℝ)..r, ‖gradient g (x + t • v)‖ := by
  refine ⟨intervalIntegrable_gradient_ray g x v 0 r, ?_⟩
  rw [abs_sub_comm, (interp_sub_eq_integral_ray g x v hv r hr).2,
    ← Real.norm_eq_abs, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.norm_integral_le_of_norm_le hr
  · apply Filter.Eventually.of_forall
    intro t _
    rw [Real.norm_eq_abs]
    exact abs_gradient_pairing_le v _
  · exact (intervalIntegrable_gradient_ray g x v 0 r).const_mul _

/-- The weighted gradient kernel is integrable on its punctured ball domain;
independent lattice input to `lm:Bus54`. -/
theorem integrableOn_gradient_kernel (d : ℕ) (hd : 0 < d)
    (g : Lattice d → ℝ) (x : Point d) (r : ℝ) (hr : 0 < r) :
    IntegrableOn (fun z => ‖gradient g z‖ * ‖z - x‖ ^ (1 - (d : ℝ)))
      (ball x r \ {x}) volume := by
  have hpow := (translated_radial_power_integral d hd x
    (1 - (d : ℝ)) r (by linarith) hr).1
  obtain ⟨C, _, hC⟩ := gradient_boundedOn_compact g (isCompact_closedBall x r)
  apply hpow.bdd_mul (measurable_gradient g).norm.aestronglyMeasurable
  filter_upwards [ae_restrict_mem (measurableSet_ball.diff (measurableSet_singleton x))]
    with z hz
  rw [norm_norm]
  exact hC z (ball_subset_closedBall hz.1)

/-- Coordinate hyperplanes have zero angular measure, so almost every ray crosses
cube faces transversally; independent lattice input to `lm:Bus54`. -/
theorem ae_sphere_coordinates_ne_zero (d : ℕ) :
    ∀ᵐ v : sphere (0 : Point d) 1 ∂(volume : Measure (Point d)).toSphere,
      ∀ i, (v : Point d) i ≠ 0 := by
  apply ae_all_iff.mpr
  intro i
  rw [ae_iff]
  have hm : MeasurableSet {v : sphere (0 : Point d) 1 | (v : Point d) i = 0} :=
    (isClosed_eq ((continuous_apply i).comp continuous_subtype_val) continuous_const).measurableSet
  simp only [not_not]
  rw [Measure.toSphere_apply' volume hm]
  have hzero : (volume : Measure (Point d)) {z | z i = 0} = 0 := by
    simpa only [ae_iff, not_not, volume_pi] using
      (Measure.ae_eval_ne (fun _ : Fin d => (volume : Measure ℝ)) i 0)
  have hcone : Ioo (0 : ℝ) 1 •
      ((Subtype.val : sphere (0 : Point d) 1 → Point d) ''
        {v : sphere (0 : Point d) 1 | (v : Point d) i = 0}) ⊆
      {z : Point d | z i = 0} := by
    rintro z ⟨t, _, w, ⟨v, hv, rfl⟩, rfl⟩
    change (v : Point d) i = 0 at hv
    change t * (v : Point d) i = 0
    rw [hv, mul_zero]
  rw [measure_mono_null hcone hzero, mul_zero]

/-- Generalized polar coordinates for nonnegative measurable functions, translated to
the center of the ball; independent lattice input to `lm:Bus54`. -/
theorem lintegral_ball_polar (d : ℕ) (hd : 0 < d) (x : Point d) (r : ℝ)
    (f : Point d → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ z in ball x r, f z) =
      ∫⁻ (v : sphere (0 : Point d) 1),
        (∫⁻ t in Ioo (0 : ℝ) r,
          ENNReal.ofReal (t ^ (d - 1)) * f (x + t • (v : Point d)))
        ∂(volume : Measure (Point d)).toSphere := by
  let : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hdim : Module.finrank ℝ (Point d) = d := by simp [Point]
  let F : Point d → ℝ≥0∞ := (ball x r).indicator f
  have hF : Measurable F := hf.indicator measurableSet_ball
  have htranslate := (measurePreserving_add_left (volume : Measure (Point d)) x).lintegral_comp hF
  rw [lintegral_indicator measurableSet_ball] at htranslate
  rw [← htranslate]
  have hp := (volume : Measure (Point d)).measurePreserving_homeomorphUnitSphereProd
  have hchange := hp.lintegral_comp_emb (Homeomorph.measurableEmbedding _)
    (fun p : sphere (0 : Point d) 1 × Ioi (0 : ℝ) =>
      F (x + (p.2 : ℝ) • (p.1 : Point d)))
  have hleft : (∫⁻ z : ({(0 : Point d)}ᶜ : Set (Point d)),
      F (x + ‖(z : Point d)‖ • (‖(z : Point d)‖⁻¹ • (z : Point d)))
      ∂(volume : Measure (Point d)).comap (↑)) =
      ∫⁻ z : Point d, F (x + z) := by
    have heq : ∀ z : ({(0 : Point d)}ᶜ : Set (Point d)),
        ‖(z : Point d)‖ • (‖(z : Point d)‖⁻¹ • (z : Point d)) = (z : Point d) := by
      intro z
      rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr z.2), one_smul]
    simp_rw [heq]
    rw [lintegral_subtype_comap (measurableSet_singleton _).compl (fun z => F (x + z)),
      restrict_compl_singleton]
  simp only [homeomorphUnitSphereProd_apply_fst_coe,
    homeomorphUnitSphereProd_apply_snd_coe] at hchange
  rw [hleft] at hchange
  have hmeas : Measurable (fun p : sphere (0 : Point d) 1 × Ioi (0 : ℝ) =>
      F (x + (p.2 : ℝ) • (p.1 : Point d))) := hF.comp (by fun_prop)
  rw [hchange, lintegral_prod _ hmeas.aemeasurable]
  apply lintegral_congr
  intro v
  have hvr : Measurable (fun t : Ioi (0 : ℝ) => F (x + (t : ℝ) • (v : Point d))) :=
    hF.comp (by fun_prop)
  rw [Measure.volumeIoiPow]
  change (∫⁻ t : Ioi (0 : ℝ), F (x + (t : ℝ) • (v : Point d))
    ∂((volume : Measure ℝ).comap (Subtype.val : Ioi (0 : ℝ) → ℝ)).withDensity
      (fun t : Ioi (0 : ℝ) => ENNReal.ofReal ((t : ℝ) ^
        (Module.finrank ℝ (Point d) - 1)))) = _
  rw [lintegral_withDensity_eq_lintegral_mul _
    (by fun_prop : Measurable (fun t : Ioi (0 : ℝ) =>
      ENNReal.ofReal ((t : ℝ) ^ (Module.finrank ℝ (Point d) - 1))))
    hvr]
  change (∫⁻ t : Ioi (0 : ℝ),
    ENNReal.ofReal ((t : ℝ) ^ (Module.finrank ℝ (Point d) - 1)) *
      F (x + (t : ℝ) • (v : Point d))
        ∂(volume : Measure ℝ).comap (Subtype.val : Ioi (0 : ℝ) → ℝ)) = _
  rw [lintegral_subtype_comap measurableSet_Ioi (fun t : ℝ =>
    ENNReal.ofReal (t ^ (Module.finrank ℝ (Point d) - 1)) * F (x + t • (v : Point d)))]
  have hv : ‖(v : Point d)‖ = 1 := mem_sphere_zero_iff_norm.mp v.2
  have hpolar : ∀ t : ℝ, 0 < t →
      ENNReal.ofReal (t ^ (Module.finrank ℝ (Point d) - 1)) *
        F (x + t • (v : Point d)) =
      (Iio r).indicator (fun t : ℝ =>
        ENNReal.ofReal (t ^ (d - 1)) * f (x + t • (v : Point d))) t := by
    intro t ht
    simp only [F, indicator, mem_ball, dist_self_add_left, norm_smul,
      Real.norm_eq_abs, abs_of_pos ht, hv, mul_one, mem_Iio, hdim]
    split_ifs <;> simp
  rw [setLIntegral_congr_fun measurableSet_Ioi hpolar,
    lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio]
  have hinter : Iio r ∩ Ioi (0 : ℝ) = Ioo 0 r := by
    ext t
    exact and_comm
  rw [hinter]

/-- Integrating the ray estimate in the radial variable gives a uniform bound by
the full ray integral; independent lattice input to `lm:Bus54`. -/
theorem lintegral_ray_oscillation_le (d : ℕ) (hd : 0 < d)
    (g : Lattice d → ℝ) (x : Point d) (v : sphere (0 : Point d) 1)
    (hv : ∀ i, (v : Point d) i ≠ 0) (r : ℝ) (hr : 0 < r) :
    (∫⁻ t in Ioo (0 : ℝ) r,
      ENNReal.ofReal (t ^ (d - 1)) *
        ENNReal.ofReal |multilinearInterpolation g x - multilinearInterpolation g (x + t • (v : Point d))|) ≤
      ENNReal.ofReal ((d : ℝ) * r ^ d) *
        ∫⁻ t in Ioo (0 : ℝ) r, ENNReal.ofReal ‖gradient g (x + t • (v : Point d))‖ := by
  have hvnorm : ‖(v : Point d)‖ = 1 := mem_sphere_zero_iff_norm.mp v.2
  let H : ℝ≥0∞ := ∫⁻ t in Ioo (0 : ℝ) r,
    ENNReal.ofReal ‖gradient g (x + t • (v : Point d))‖
  have hpoint (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) r) :
      ENNReal.ofReal |multilinearInterpolation g x - multilinearInterpolation g (x + t • (v : Point d))| ≤
        ENNReal.ofReal (d : ℝ) * H := by
    have hb := (interp_ray_bound g x (v : Point d) hv t ht.1.le).2
    rw [hvnorm, mul_one] at hb
    have hi : IntegrableOn (fun s : ℝ => ‖gradient g (x + s • (v : Point d))‖)
        (Ioo 0 t) volume :=
      ((intervalIntegrable_gradient_ray g x (v : Point d) 0 t).1).mono_set Ioo_subset_Ioc_self
    have hint : ENNReal.ofReal
        (∫ s in (0 : ℝ)..t, ‖gradient g (x + s • (v : Point d))‖) =
        ∫⁻ s in Ioo (0 : ℝ) t, ENNReal.ofReal ‖gradient g (x + s • (v : Point d))‖ := by
      rw [intervalIntegral.integral_of_le ht.1.le, integral_Ioc_eq_integral_Ioo]
      exact ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall (fun _ => norm_nonneg _))
    calc
      _ ≤ ENNReal.ofReal ((d : ℝ) *
          ∫ s in (0 : ℝ)..t, ‖gradient g (x + s • (v : Point d))‖) :=
        ENNReal.ofReal_le_ofReal hb
      _ = ENNReal.ofReal (d : ℝ) *
          ∫⁻ s in Ioo (0 : ℝ) t, ENNReal.ofReal ‖gradient g (x + s • (v : Point d))‖ := by
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg d), hint]
      _ ≤ _ := by
        gcongr
        exact lintegral_mono_set (Ioo_subset_Ioo le_rfl ht.2.le)
  calc
    _ ≤ ∫⁻ _t in Ioo (0 : ℝ) r,
        ENNReal.ofReal (r ^ (d - 1)) * (ENNReal.ofReal (d : ℝ) * H) := by
      apply setLIntegral_mono' measurableSet_Ioo
      intro t ht
      exact mul_le_mul (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ ht.1.le ht.2.le _))
        (hpoint t ht) zero_le zero_le
    _ = ENNReal.ofReal ((d : ℝ) * r ^ d) * H := by
      rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero]
      have hpow : r ^ d = r ^ (d - 1) * r := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ d)]
      rw [hpow]
      simp only [ENNReal.ofReal_mul (Nat.cast_nonneg _),
        ENNReal.ofReal_mul (pow_nonneg hr.le _)]
      ac_rfl

/-- Polar coordinates cancel the radial Jacobian against the singular kernel;
independent lattice input to `lm:Bus54`. -/
theorem lintegral_gradient_kernel_polar (d : ℕ) (hd : 0 < d)
    (g : Lattice d → ℝ) (x : Point d) (r : ℝ) :
    (∫⁻ z in ball x r \ {x},
      ENNReal.ofReal (‖gradient g z‖ * ‖z - x‖ ^ (1 - (d : ℝ)))) =
      ∫⁻ (v : sphere (0 : Point d) 1),
        (∫⁻ t in Ioo (0 : ℝ) r, ENNReal.ofReal ‖gradient g (x + t • (v : Point d))‖)
        ∂(volume : Measure (Point d)).toSphere := by
  let : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  rw [Measure.restrict_congr_set (sdiff_null_ae_eq_self (measure_singleton x))]
  have hm : Measurable (fun z : Point d =>
      ENNReal.ofReal (‖gradient g z‖ * ‖z - x‖ ^ (1 - (d : ℝ)))) :=
    ((measurable_gradient g).norm.mul ((measurable_id.sub_const x).norm.pow_const _)).ennreal_ofReal
  rw [lintegral_ball_polar d hd x r _ hm]
  apply lintegral_congr
  intro v
  apply setLIntegral_congr_fun measurableSet_Ioo
  intro t ht
  have hvnorm : ‖(v : Point d)‖ = 1 := mem_sphere_zero_iff_norm.mp v.2
  have hexp : ((d - 1 : ℕ) : ℝ) + (1 - (d : ℝ)) = 0 := by
    rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
    ring
  have hcancel : t ^ (d - 1) * t ^ (1 - (d : ℝ)) = 1 := by
    rw [← Real.rpow_natCast, ← Real.rpow_add ht.1, hexp, Real.rpow_zero]
  simp only [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht.1,
    hvnorm, mul_one]
  rw [← ENNReal.ofReal_mul (pow_nonneg ht.1.le _)]
  have heq : t ^ (d - 1) *
      (‖gradient g (x + t • (v : Point d))‖ * t ^ (1 - (d : ℝ))) =
      ‖gradient g (x + t • (v : Point d))‖ := by
    calc
      _ = ‖gradient g (x + t • (v : Point d))‖ *
          (t ^ (d - 1) * t ^ (1 - (d : ℝ))) := by ring
      _ = _ := by rw [hcancel, mul_one]
  rw [heq]

/-- Integrate the piecewise FTC estimate over directions using Tonelli's theorem;
independent lattice input to `lm:Bus54`. -/
theorem lintegral_ball_oscillation_le (d : ℕ) (hd : 0 < d)
    (g : Lattice d → ℝ) (x : Point d) (r : ℝ) (hr : 0 < r) :
    (∫⁻ z in ball x r, ENNReal.ofReal |multilinearInterpolation g x - multilinearInterpolation g z|) ≤
      ENNReal.ofReal ((d : ℝ) * r ^ d) *
        ∫⁻ z in ball x r \ {x},
          ENNReal.ofReal (‖gradient g z‖ * ‖z - x‖ ^ (1 - (d : ℝ))) := by
  have hm : Measurable (fun z => ENNReal.ofReal |multilinearInterpolation g x - multilinearInterpolation g z|) :=
    (continuous_const.sub (continuous_interp g)).abs.measurable.ennreal_ofReal
  rw [lintegral_ball_polar d hd x r _ hm, lintegral_gradient_kernel_polar d hd g x r,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [ae_sphere_coordinates_ne_zero d] with v hv
  exact lintegral_ray_oscillation_le d hd g x v hv r hr

/-- The average oscillation of a multilinear lattice interpolant is bounded by its
weighted gradient integral; independent lattice input to `lm:Bus54`. -/
theorem interpolation_ray_estimate (d : ℕ) (hd : 0 < d) :
    ∃ K : ℝ, 0 < K ∧ ∀ (g : Lattice d → ℝ) (x : Point d)
      (r : ℝ), 0 < r →
      IntegrableOn (fun z => |multilinearInterpolation g x - multilinearInterpolation g z|)
        (Metric.ball x r) volume ∧
      IntegrableOn (fun z => ‖gradient g z‖ * ‖z - x‖ ^ (1 - (d : ℝ)))
        (Metric.ball x r \ {x}) volume ∧
      ((volume : Measure (Point d)).real (Metric.ball x r))⁻¹ *
        (∫ z in Metric.ball x r, |multilinearInterpolation g x - multilinearInterpolation g z|) ≤
      K * ∫ z in Metric.ball x r \ {x},
        ‖gradient g z‖ * ‖z - x‖ ^ (1 - (d : ℝ)) := by
  let : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  let V : ℝ := (volume : Measure (Point d)).real (ball 0 1)
  have hV : 0 < V := ENNReal.toReal_pos
    (ne_of_gt (measure_ball_pos volume (0 : Point d) zero_lt_one)) measure_ball_ne_top
  refine ⟨(d : ℝ) / V, div_pos (Nat.cast_pos.mpr hd) hV, ?_⟩
  intro g x r hr
  have hi := integrableOn_interp_oscillation g x r
  have hk := integrableOn_gradient_kernel d hd g x r hr
  refine ⟨hi, hk, ?_⟩
  -- Convert the nonnegative polar-coordinate estimate to ordinary integrals.
  have hosc := ofReal_integral_eq_lintegral_ofReal hi
    (Filter.Eventually.of_forall (fun z => abs_nonneg (multilinearInterpolation g x - multilinearInterpolation g z)))
  have hker0 (z : Point d) :
      0 ≤ ‖gradient g z‖ * ‖z - x‖ ^ (1 - (d : ℝ)) :=
    mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)
  have hker := ofReal_integral_eq_lintegral_ofReal hk
    (Filter.Eventually.of_forall hker0)
  have hbound := lintegral_ball_oscillation_le d hd g x r hr
  have hcoeff : 0 ≤ (d : ℝ) * r ^ d := mul_nonneg (Nat.cast_nonneg d) (pow_nonneg hr.le d)
  rw [← hosc, ← hker, ← ENNReal.ofReal_mul hcoeff] at hbound
  have hnum : (∫ z in ball x r, |multilinearInterpolation g x - multilinearInterpolation g z|) ≤
      ((d : ℝ) * r ^ d) *
        ∫ z in ball x r \ {x}, ‖gradient g z‖ * ‖z - x‖ ^ (1 - (d : ℝ)) :=
    (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hcoeff (integral_nonneg hker0))).mp hbound
  -- Haar scaling gives the ball volume and cancels the radius factor.
  have hdim : Module.finrank ℝ (Point d) = d := by simp [Point]
  have hvol : (volume : Measure (Point d)).real (ball x r) = r ^ d * V := by
    change ((volume : Measure (Point d)) (ball x r)).toReal = _
    rw [Measure.addHaar_ball_of_pos volume x hr, hdim, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg hr.le d)]
    rfl
  rw [hvol]
  calc
    _ ≤ (r ^ d * V)⁻¹ * (((d : ℝ) * r ^ d) *
        ∫ z in ball x r \ {x}, ‖gradient g z‖ * ‖z - x‖ ^ (1 - (d : ℝ))) :=
      mul_le_mul_of_nonneg_left hnum (inv_nonneg.mpr (mul_nonneg (pow_nonneg hr.le d) hV.le))
    _ = _ := by
      field_simp [ne_of_gt (pow_pos hr d), hV.ne']

end ErgodicTheory.Shape
end
