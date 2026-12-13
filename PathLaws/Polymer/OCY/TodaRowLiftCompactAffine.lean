module

public import PathLaws.Polymer.OCY.TodaRowLiftDiffusion
public import PathLaws.Polymer.OCY.TodaRowLiftCompactStochastic

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ContDiff Topology NNReal ENNReal

namespace PathLaws.Polymer.OCY

private theorem compact_affine_continuous_control {E F : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup F]
    (S : Set E) (hS : IsCompact S) (g : E → F) (hg : Continuous g)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ z ∈ S, ∀ v, ‖v‖ < r → ‖g (z + v) - g z‖ < ε := by
  let U : Set (E × E) := {q | ‖g (q.1 + q.2) - g q.1‖ < ε}
  have hU : IsOpen U := isOpen_lt
    ((hg.comp (continuous_fst.add continuous_snd)).sub (hg.comp continuous_fst)).norm
    continuous_const
  have htube : U ∈ (𝓝ˢ S) ×ˢ 𝓝 (0 : E) :=
    hS.mem_nhdsSet_prod_of_forall (fun z _ => by
      rw [← nhds_prod_eq]
      apply hU.mem_nhds
      change ‖g (z + 0) - g z‖ < ε
      simpa only [add_zero, sub_self, norm_zero] using hε)
  obtain ⟨V, hV, W, hW, hVW⟩ := Filter.mem_prod_iff.mp htube
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hW
  refine ⟨r, hr, ?_⟩
  intro z hz v hv
  change (z, v) ∈ U
  apply hVW ⟨subset_of_mem_nhdsSet hV hz, hball ?_⟩
  simpa only [Metric.mem_ball, dist_zero_right] using hv

/-- A single radius controls the second order Taylor remainder at moving
base points near every start in a compact set. The Hessian is that of the
original fixed test, so the bound also applies to shared and independent
affine driver increments. This is the deterministic uniformity step for
`runs/KM-TODA-SEMIGROUP-435/plan.md`, step 1, extending the Taylor argument
used by `toda_row_lift_diffusion_generator`; the integral identity and its
integrability certificate are supplied by `row_scalar_taylor_integral`. -/
theorem row_affine_compact_taylor_remainder {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : E → ℝ) (hg : ContDiff ℝ ∞ g)
    (S : Set E) (hS : IsCompact S) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ S, ∀ p v : E,
      ‖p - z‖ ≤ δ → ‖v‖ ≤ δ →
      IntervalIntegrable (fun u : ℝ => (1 - u) *
        fderiv ℝ (fun x => fderiv ℝ g x v) (p + u • v) v) volume 0 1 ∧
      |g (p + v) - g p - fderiv ℝ g p v -
        (1 / 2 : ℝ) * fderiv ℝ (fun x => fderiv ℝ g x v) z v| ≤ ε * ‖v‖ ^ 2 := by
  -- Compactness gives uniform operator-norm control of the fixed Hessian.
  let D := fderiv ℝ (fderiv ℝ g)
  have hg' : ContDiff ℝ ∞ (fderiv ℝ g) := hg.fderiv_right (by simp)
  have hD : Continuous D := hg'.continuous_fderiv (by simp)
  obtain ⟨r, hr, hcontrol⟩ := compact_affine_continuous_control S hS D hD ε hε
  have hdir (q v : E) : fderiv ℝ (fun x => fderiv ℝ g x v) q v = D q v v := by
    rw [fderiv_clm_apply (hg'.differentiable (by simp) q) (differentiableAt_const v)]
    simp only [add_apply, ContinuousLinearMap.comp_apply, fderiv_const_apply,
      zero_apply, map_zero, zero_add, ContinuousLinearMap.flip_apply, D]
  refine ⟨r / 3, by positivity, ?_⟩
  intro z hz p v hp hv
  obtain ⟨hi, he⟩ := row_scalar_taylor_integral g hg p v 1
  simp only [mul_one, one_smul, one_pow, one_mul] at hi he
  refine ⟨hi, ?_⟩
  -- Every point of the Taylor segment stays in the same uniform tube.
  have hsegment (u : ℝ) (hu : u ∈ uIoc (0 : ℝ) 1) :
      |fderiv ℝ (fun x => fderiv ℝ g x v) (p + u • v) v -
        fderiv ℝ (fun x => fderiv ℝ g x v) z v| ≤ ε * ‖v‖ ^ 2 := by
    rw [uIoc_of_le zero_le_one] at hu
    have hnorm : ‖p + u • v - z‖ < r := by
      have hsub : p + u • v - z = (p - z) + u • v := by abel
      rw [hsub]
      have hvu : ‖u • v‖ ≤ ‖v‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hu.1.le]
        exact mul_le_of_le_one_left (norm_nonneg _) hu.2
      exact ((norm_add_le _ _).trans (add_le_add hp (hvu.trans hv))).trans_lt
        (by linarith)
    have hclose : ‖D (p + u • v) - D z‖ ≤ ε := by
      have hh := hcontrol z hz (p + u • v - z) hnorm
      simpa only [add_sub_cancel] using hh.le
    rw [hdir, hdir]
    have heval : D (p + u • v) v v - D z v v = (D (p + u • v) - D z) v v := by
      simp only [sub_apply]
    rw [heval, ← Real.norm_eq_abs]
    calc
      _ ≤ ‖(D (p + u • v) - D z) v‖ * ‖v‖ := (ContinuousLinearMap.le_opNorm _ _)
      _ ≤ (‖D (p + u • v) - D z‖ * ‖v‖) * ‖v‖ :=
        mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ ≤ (ε * ‖v‖) * ‖v‖ := by gcongr
      _ = ε * ‖v‖ ^ 2 := by ring
  -- Subtract the constant Hessian inside the certified Taylor integral.
  have hunit : (∫ u : ℝ in 0..1, 1 - u) = (1 / 2 : ℝ) := by
    have hid : IntervalIntegrable (fun u : ℝ => u) volume 0 1 :=
      continuous_id.intervalIntegrable 0 1
    rw [intervalIntegral.integral_sub intervalIntegrable_const hid,
      intervalIntegral.integral_const, integral_id]
    norm_num
  have hc : IntervalIntegrable (fun u : ℝ => (1 - u) *
      fderiv ℝ (fun x => fderiv ℝ g x v) z v) volume 0 1 :=
    ((continuous_const.sub continuous_id).mul continuous_const).intervalIntegrable 0 1
  have hbound (u : ℝ) (hu : u ∈ uIoc (0 : ℝ) 1) :
      ‖(1 - u) * (fderiv ℝ (fun x => fderiv ℝ g x v) (p + u • v) v -
        fderiv ℝ (fun x => fderiv ℝ g x v) z v)‖ ≤ ε * ‖v‖ ^ 2 := by
    have hu' : u ∈ Ioc (0 : ℝ) 1 := (uIoc_of_le (show (0 : ℝ) ≤ 1 from zero_le_one)) ▸ hu
    rw [norm_mul, Real.norm_eq_abs (1 - u), abs_of_nonneg (sub_nonneg.mpr hu'.2)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith only [hu'.1])).trans
      (hsegment u hu)
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  rw [he]
  have hid : (∫ u : ℝ in 0..1, (1 - u) *
      (fderiv ℝ (fun x => fderiv ℝ g x v) (p + u • v) v -
        fderiv ℝ (fun x => fderiv ℝ g x v) z v)) =
      (∫ u : ℝ in 0..1, (1 - u) *
        fderiv ℝ (fun x => fderiv ℝ g x v) (p + u • v) v) -
      (1 / 2 : ℝ) * fderiv ℝ (fun x => fderiv ℝ g x v) z v := by
    simp_rw [mul_sub]
    rw [intervalIntegral.integral_sub hi hc, intervalIntegral.integral_mul_const, hunit]
  rw [hid] at hb
  simpa only [sub_zero, abs_one, mul_one, Real.norm_eq_abs] using hb

private theorem affine_hessian_integral_continuous {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (D : E → E →L[ℝ] E →L[ℝ] ℝ) (hD : Continuous D) :
    Continuous (fun q : (E × ℝ) × E => ∫ u : ℝ in 0..1,
      (1 - u) * (D (q.1.1 + (u * q.1.2) • q.2) q.2 q.2 - D q.1.1 q.2 q.2)) := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    have hp : Continuous (fun a : ((E × ℝ) × E) × ℝ =>
        a.1.1.1 + (a.2 * a.1.1.2) • a.1.2) :=
      continuous_fst.fst.fst.add
        ((continuous_snd.mul continuous_fst.fst.snd).smul continuous_fst.snd)
    exact (continuous_const.sub continuous_snd).mul
      (((hD.comp hp).clm_apply continuous_fst.snd).clm_apply continuous_fst.snd |>.sub
        (((hD.comp continuous_fst.fst.fst).clm_apply continuous_fst.snd).clm_apply
          continuous_fst.snd))

private theorem affine_hessian_integral_bound {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (D : E → E →L[ℝ] E →L[ℝ] ℝ) (hD : Continuous D)
    (C : ℝ) (hC : ∀ p, ‖D p‖ ≤ C) (q : E × ℝ) (x : E) :
    IntervalIntegrable (fun u : ℝ => (1 - u) *
      (D (q.1 + (u * q.2) • x) x x - D q.1 x x)) volume 0 1 ∧
    ‖∫ u : ℝ in 0..1, (1 - u) *
      (D (q.1 + (u * q.2) • x) x x - D q.1 x x)‖ ≤ (2 * C) * ‖x‖ ^ 2 := by
  let K := fun (q : E × ℝ) (x : E) => ∫ u : ℝ in 0..1,
    (1 - u) * (D (q.1 + (u * q.2) • x) x x - D q.1 x x)
  have hDb (p x : E) : ‖D p x x‖ ≤ C * ‖x‖ ^ 2 := by
    calc
      _ ≤ ‖D p x‖ * ‖x‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (‖D p‖ * ‖x‖) * ‖x‖ := by
        gcongr
        exact ContinuousLinearMap.le_opNorm _ _
      _ ≤ (C * ‖x‖) * ‖x‖ := by gcongr; exact hC p
      _ = C * ‖x‖ ^ 2 := by ring
  have hKb (q : E × ℝ) (x : E) : ‖K q x‖ ≤ (2 * C) * ‖x‖ ^ 2 := by
    have hb (u : ℝ) (hu : u ∈ uIoc (0 : ℝ) 1) :
        ‖(1 - u) * (D (q.1 + (u * q.2) • x) x x - D q.1 x x)‖ ≤
          (2 * C) * ‖x‖ ^ 2 := by
      rw [uIoc_of_le zero_le_one] at hu
      rw [norm_mul, Real.norm_eq_abs (1 - u), abs_of_nonneg (sub_nonneg.mpr hu.2)]
      calc
        _ ≤ ‖D (q.1 + (u * q.2) • x) x x - D q.1 x x‖ :=
          mul_le_of_le_one_left (norm_nonneg _) (by linarith only [hu.1])
        _ ≤ ‖D (q.1 + (u * q.2) • x) x x‖ + ‖D q.1 x x‖ := norm_sub_le _ _
        _ ≤ C * ‖x‖ ^ 2 + C * ‖x‖ ^ 2 := add_le_add (hDb _ _) (hDb _ _)
        _ = (2 * C) * ‖x‖ ^ 2 := by ring
    simpa only [K, sub_zero, abs_one, mul_one] using
      intervalIntegral.norm_integral_le_of_norm_le_const hb
  refine ⟨?_, hKb q x⟩
  apply Continuous.intervalIntegrable
  exact (continuous_const.sub continuous_id).mul
    ((((hD.comp (continuous_const.add
      ((continuous_id.mul_const q.2).smul continuous_const))).clm_apply
      continuous_const).clm_apply continuous_const).sub continuous_const)

private theorem affine_taylor_error_eq_integral {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : E → ℝ) (hg : ContDiff ℝ ∞ g) (z : E) (s : ℝ) (x : E) :
    g (z + s • x) - g z - s * fderiv ℝ g z x -
      s ^ 2 * (1 / 2 : ℝ) * fderiv ℝ (fun p => fderiv ℝ g p x) z x =
      s ^ 2 * ∫ u : ℝ in 0..1, (1 - u) *
        (fderiv ℝ (fderiv ℝ g) (z + (u * s) • x) x x -
          fderiv ℝ (fderiv ℝ g) z x x) := by
  let D := fderiv ℝ (fderiv ℝ g)
  have hg' : ContDiff ℝ ∞ (fderiv ℝ g) := hg.fderiv_right (by simp)
  have hdir (q v : E) : fderiv ℝ (fun x => fderiv ℝ g x v) q v = D q v v := by
    rw [fderiv_clm_apply (hg'.differentiable (by simp) q) (differentiableAt_const v)]
    simp only [add_apply, ContinuousLinearMap.comp_apply, fderiv_const_apply,
      zero_apply, map_zero, zero_add, ContinuousLinearMap.flip_apply, D]
  have hunit : (∫ u : ℝ in 0..1, 1 - u) = (1 / 2 : ℝ) := by
    have hi : IntervalIntegrable (fun u : ℝ => u) volume 0 1 :=
      continuous_id.intervalIntegrable 0 1
    rw [intervalIntegral.integral_sub intervalIntegrable_const hi,
      intervalIntegral.integral_const, integral_id]
    norm_num
  obtain ⟨hi, ht⟩ := row_scalar_taylor_integral g hg z x s
  simp_rw [hdir] at hi ht ⊢
  have hc : IntervalIntegrable (fun u : ℝ => (1 - u) * D z x x) volume 0 1 :=
    ((continuous_const.sub continuous_id).mul continuous_const).intervalIntegrable 0 1
  simp_rw [mul_sub]
  rw [intervalIntegral.integral_sub hi hc, intervalIntegral.integral_mul_const, hunit, ht]
  ring

/-- The integrated Taylor error is uniform over compact starts under any
fixed driver law with a finite quadratic moment. Joint start and scale
continuity, rather than pointwise convergence of moving pullbacks, supplies
one radius. This is the integrated remainder step of
`runs/KM-TODA-SEMIGROUP-435/plan.md`, step 1, extending
`row_scalar_taylor_integral` used by `toda_row_lift_diffusion_generator`. -/
theorem row_affine_compact_integrated_taylor {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (g : E → ℝ) (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g)
    (ν : Measure E) (hν : Integrable (fun x : E => ‖x‖ ^ 2) ν)
    (S : Set E) (hS : IsCompact S) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s : ℝ, |s| < δ → ∀ z ∈ S,
      Integrable (fun x => g (z + s • x) - g z - s * fderiv ℝ g z x -
        s ^ 2 * (1 / 2 : ℝ) * fderiv ℝ (fun p => fderiv ℝ g p x) z x) ν ∧
      |∫ x, g (z + s • x) - g z - s * fderiv ℝ g z x -
        s ^ 2 * (1 / 2 : ℝ) * fderiv ℝ (fun p => fderiv ℝ g p x) z x ∂ν| ≤
          ε * s ^ 2 := by
  let : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
  let : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
  let : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
  let D := fderiv ℝ (fderiv ℝ g)
  have hg' : ContDiff ℝ ∞ (fderiv ℝ g) := hg.fderiv_right (by simp)
  have hD : Continuous D := hg'.continuous_fderiv (by simp)
  have hDc : HasCompactSupport D := (hgc.fderiv ℝ).fderiv ℝ
  obtain ⟨C, hC⟩ := hDc.exists_bound_of_continuous (f := D) hD
  let K := fun (q : E × ℝ) (x : E) => ∫ u : ℝ in 0..1,
    (1 - u) * (D (q.1 + (u * q.2) • x) x x - D q.1 x x)
  -- A single global Hessian bound dominates every start and scale.
  have hKb (q : E × ℝ) (x : E) : ‖K q x‖ ≤ (2 * C) * ‖x‖ ^ 2 :=
    (affine_hessian_integral_bound D hD C hC q x).2
  have hK : Continuous (Function.uncurry K) := affine_hessian_integral_continuous D hD
  have hKi (q : E × ℝ) : Integrable (K q) ν :=
    (hν.const_mul (2 * C)).mono'
      (hK.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      (ae_of_all _ (hKb q))
  -- Dominated integration preserves joint continuity in start and scale.
  have hI : Continuous (fun q : E × ℝ => ∫ x, K q x ∂ν) := by
    apply continuous_of_dominated (bound := fun x => (2 * C) * ‖x‖ ^ 2)
    · intro q
      exact (hK.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    · intro q
      exact ae_of_all _ (hKb q)
    · exact hν.const_mul (2 * C)
    · exact ae_of_all _ fun x => hK.comp (continuous_id.prodMk continuous_const)
  have hI0 (z : E) : (∫ x, K (z, 0) x ∂ν) = 0 := by
    simp only [K, mul_zero, zero_smul, add_zero, sub_self, mul_zero,
      intervalIntegral.integral_zero, integral_zero]
  obtain ⟨δ, hδ, hδb⟩ := compact_affine_continuous_control
    ((fun z : E => (z, (0 : ℝ))) '' S)
    (hS.image (continuous_id.prodMk continuous_const))
    (fun q : E × ℝ => ∫ x, K q x ∂ν) hI ε hε
  refine ⟨δ, hδ, ?_⟩
  intro s hs z hz
  have hb := hδb (z, 0) ⟨z, hz, rfl⟩ (0, s) (by
    simpa only [Prod.norm_def, norm_zero, Real.norm_eq_abs,
      max_eq_right (abs_nonneg s)] using hs)
  simp only [Prod.mk_add_mk, add_zero, zero_add, hI0, sub_zero, Real.norm_eq_abs] at hb
  have he (x : E) : g (z + s • x) - g z - s * fderiv ℝ g z x -
      s ^ 2 * (1 / 2 : ℝ) * fderiv ℝ (fun p => fderiv ℝ g p x) z x =
        s ^ 2 * K (z, s) x := affine_taylor_error_eq_integral g hg z s x
  simp_rw [he]
  refine ⟨(hKi (z, s)).const_mul _, ?_⟩
  rw [integral_const_mul, abs_mul, abs_of_nonneg (sq_nonneg s)]
  exact (mul_le_mul_of_nonneg_left hb.le (sq_nonneg s)).trans_eq (mul_comm _ _)

/-- The integrated compact-uniform Taylor remainder remains uniform after
multiplication by the actual Whittaker numerator and division by the start
denominator. This is the normalization step in
`runs/KM-TODA-SEMIGROUP-435/plan.md`, step 1, using
`whittaker_values_ground_state`,
`toda_row_lift_compact_whittaker_lower_bound`, and the numerator of
`toda_row_lift_diffusion_generator`. This estimate concerns the Taylor
error only; it does not assert a limit for the killing factor. -/
theorem toda_row_lift_compact_normalized_taylor (n : ℕ)
    (ψ : TodaState n → ℝ) (hψ : ∀ y, whittaker_value n y (ψ y))
    (f : TodaState (n + 1) × TodaState n → ℝ)
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (ν : Measure (TodaState (n + 1) × TodaState n))
    (hν : Integrable (fun x => ‖x‖ ^ 2) ν)
    (S : Set (TodaState (n + 1) × TodaState n)) (hS : IsCompact S)
    (ε : ℝ) (hε : 0 < ε) :
    let g := fun p : TodaState (n + 1) × TodaState n => ψ p.2 * f p
    ∃ δ : ℝ, 0 < δ ∧ ∀ s : ℝ, |s| < δ → ∀ z ∈ S,
      Integrable (fun x => (g (z + s • x) - g z - s * fderiv ℝ g z x -
        s ^ 2 * (1 / 2 : ℝ) * fderiv ℝ (fun p => fderiv ℝ g p x) z x) / ψ z.2) ν ∧
      |(∫ x, g (z + s • x) - g z - s * fderiv ℝ g z x -
        s ^ 2 * (1 / 2 : ℝ) * fderiv ℝ (fun p => fderiv ℝ g p x) z x ∂ν) / ψ z.2| ≤
          ε * s ^ 2 := by
  intro g
  have hg : ContDiff ℝ ∞ g :=
    ((whittaker_values_ground_state n ψ hψ).1.comp contDiff_snd).mul hf
  have hgc : HasCompactSupport g := hfc.mul_left
  obtain ⟨c, hc, hcS⟩ := toda_row_lift_compact_whittaker_lower_bound n ψ hψ S hS
  obtain ⟨δ, hδ, hb⟩ := row_affine_compact_integrated_taylor g hg hgc ν hν S hS
    (ε * c) (mul_pos hε hc)
  refine ⟨δ, hδ, ?_⟩
  intro s hs z hz
  obtain ⟨hi, he⟩ := hb s hs z hz
  refine ⟨hi.div_const _, ?_⟩
  rw [abs_div, abs_of_pos (hψ z.2).2.1]
  apply (div_le_iff₀ (hψ z.2).2.1).mpr
  calc
    _ ≤ (ε * c) * s ^ 2 := he
    _ ≤ (ε * ψ z.2) * s ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hcS z hz) hε.le)
        (sq_nonneg s)
    _ = (ε * s ^ 2) * ψ z.2 := by ring

private theorem affine_diagonal_mul {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ψ f : E → ℝ) (hψ : ContDiff ℝ 2 ψ) (hf : ContDiff ℝ 2 f) (x v : E) :
    fderiv ℝ (fun y => fderiv ℝ (fun z => ψ z * f z) y v) x v =
      f x * fderiv ℝ (fun y => fderiv ℝ ψ y v) x v +
        2 * fderiv ℝ ψ x v * fderiv ℝ f x v +
          ψ x * fderiv ℝ (fun y => fderiv ℝ f y v) x v := by
  -- The fixed-direction first derivatives are C¹, so the second product rule applies.
  have hdψ : ContDiff ℝ 1 (fun y => fderiv ℝ ψ y v) :=
    (hψ.fderiv_right (by norm_num)).clm_apply contDiff_const
  have hdf : ContDiff ℝ 1 (fun y => fderiv ℝ f y v) :=
    (hf.fderiv_right (by norm_num)).clm_apply contDiff_const
  have hd (y) : fderiv ℝ (fun z => ψ z * f z) y v =
      ψ y * fderiv ℝ f y v + f y * fderiv ℝ ψ y v := by
    rw [fderiv_fun_mul (hψ.differentiable (by norm_num) y)
      (hf.differentiable (by norm_num) y)]
    rfl
  simp_rw [hd]
  rw [fderiv_fun_add (f := fun y => ψ y * fderiv ℝ f y v)
    (g := fun y => f y * fderiv ℝ ψ y v)
    ((hψ.differentiable (by norm_num) x).mul (hdf.differentiable (by norm_num) x))
    ((hf.differentiable (by norm_num) x).mul (hdψ.differentiable (by norm_num) x)),
    fderiv_fun_mul (hψ.differentiable (by norm_num) x)
      (hdf.differentiable (by norm_num) x),
    fderiv_fun_mul (hf.differentiable (by norm_num) x)
      (hdψ.differentiable (by norm_num) x)]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

private theorem affine_shared_second {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (hf : ContDiff ℝ ∞ f) (z u v : E) :
    fderiv ℝ (fun p => fderiv ℝ f p (u + v)) z (u + v) =
      fderiv ℝ (fun p => fderiv ℝ f p u) z u +
      fderiv ℝ (fun p => fderiv ℝ f p v) z v +
      2 * fderiv ℝ (fun p => fderiv ℝ f p u) z v := by
  have hd (a b : E) : fderiv ℝ (fun p => fderiv ℝ f p a) z b =
      fderiv ℝ (fderiv ℝ f) z b a := by
    rw [fderiv_clm_apply
      ((hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp) z)
      (differentiableAt_const a)]
    simp only [add_apply, ContinuousLinearMap.comp_apply,
      fderiv_const_apply, zero_apply, map_zero, zero_add, ContinuousLinearMap.flip_apply]
  rw [hd, hd, hd, hd]
  have hsym := (hf.contDiffAt (x := z)).isSymmSndFDerivAt (by simp) u v
  simp only [map_add, add_apply]
  rw [hsym]
  ring

/-- The shared directions have mixed covariance one; the independent final
scalar adds its upper diagonal. Conjugating their killed numerator gives
exactly the affine generator in `toda_row_lift_diffusion_generator`.
This is the covariance and normalized drift algebra in
`runs/KM-TODA-SEMIGROUP-435/plan.md`, step 1, using
`whittaker_values_ground_state` and `PathLaws.hessian_affine_pullback`. -/
theorem toda_row_lift_affine_ground_state_conjugation (n : ℕ)
    (ψ : TodaState n → ℝ) (hψ : ∀ y, whittaker_value n y (ψ y))
    (f : TodaState (n + 1) × TodaState n → ℝ) (hf : ContDiff ℝ ∞ f)
    (z : TodaState (n + 1) × TodaState n) :
    let U := TodaState (n + 1)
    let V := TodaState n
    let E := U × V
    let X := fun j : Fin (n + 2) => ((Pi.single j 1 : U), (0 : V))
    let Y := fun i : Fin (n + 1) => ((0 : U), (Pi.single i 1 : V))
    let γ := fun (y : V) (i : Fin (n + 1)) => fderiv ℝ ψ y (Pi.single i 1) / ψ y
    let g := fun p : E => ψ p.2 * f p
    ((1 / 2 : ℝ) * ((∑ i : Fin (n + 1),
      fderiv ℝ (fun p => fderiv ℝ g p (X i.castSucc + Y i)) z (X i.castSucc + Y i)) +
      fderiv ℝ (fun p => fderiv ℝ g p (X (Fin.last (n + 1)))) z (X (Fin.last (n + 1)))) -
      (∑ i : Fin n, Real.exp (z.2 i.succ - z.2 i.castSucc)) * g z) / ψ z.2 =
    (1 / 2 : ℝ) * ((∑ j : Fin (n + 2),
      fderiv ℝ (fun p => fderiv ℝ f p (X j)) z (X j)) +
      ∑ i : Fin (n + 1), fderiv ℝ (fun p => fderiv ℝ f p (Y i)) z (Y i)) +
      (∑ i : Fin (n + 1), fderiv ℝ (fun p => fderiv ℝ f p (X i.castSucc)) z (Y i)) +
      ∑ i : Fin (n + 1), γ z.2 i * (fderiv ℝ f z (Y i) + fderiv ℝ f z (X i.castSucc)) := by
  intro U V E X Y γ g
  let P := fun p : E => ψ p.2
  have hs := (whittaker_values_ground_state n ψ hψ).1
  have hP : ContDiff ℝ ∞ P := hs.comp contDiff_snd
  have hfirst (v : E) : fderiv ℝ P z v = fderiv ℝ ψ z.2 v.2 := by
    rw [show P = ψ ∘ Prod.snd from rfl,
      fderiv_comp z (hs.differentiable (by simp) _) differentiableAt_snd, fderiv_snd]
    rfl
  have hsecond (v : E) : fderiv ℝ (fun p => fderiv ℝ P p v) z v =
      fderiv ℝ (fun p => fderiv ℝ ψ p v.2) z.2 v.2 := by
    have h := PathLaws.hessian_affine_pullback ψ hs
      (ContinuousLinearMap.snd ℝ U V) (0 : V) z v
    simpa only [ContinuousLinearMap.coe_snd', add_zero, P] using h
  let e := X (Fin.last (n + 1))
  have hlast : fderiv ℝ (fun p => fderiv ℝ g p e) z e =
      ψ z.2 * fderiv ℝ (fun p => fderiv ℝ f p e) z e := by
    rw [show g = fun p => P p * f p from rfl,
      affine_diagonal_mul P f (hP.of_le (by norm_num)) (hf.of_le (by norm_num)),
      hfirst, hsecond]
    change f z * fderiv ℝ (fun p => fderiv ℝ ψ p (0 : V)) z.2 0 +
      2 * fderiv ℝ ψ z.2 0 * fderiv ℝ f z e + _ = _
    simp only [map_zero, mul_zero, zero_mul, zero_add, P]
    rfl
  have hshared (i : Fin (n + 1)) :
      fderiv ℝ (fun p => fderiv ℝ g p (X i.castSucc + Y i)) z (X i.castSucc + Y i) =
      f z * fderiv ℝ (fun p => fderiv ℝ ψ p (Pi.single i 1)) z.2 (Pi.single i 1) +
      2 * fderiv ℝ ψ z.2 (Pi.single i 1) *
        (fderiv ℝ f z (Y i) + fderiv ℝ f z (X i.castSucc)) +
      ψ z.2 * (fderiv ℝ (fun p => fderiv ℝ f p (X i.castSucc)) z (X i.castSucc) +
        fderiv ℝ (fun p => fderiv ℝ f p (Y i)) z (Y i) +
        2 * fderiv ℝ (fun p => fderiv ℝ f p (X i.castSucc)) z (Y i)) := by
    rw [show g = fun p => P p * f p from rfl,
      affine_diagonal_mul P f (hP.of_le (by norm_num)) (hf.of_le (by norm_num)),
      hfirst, hsecond, affine_shared_second f hf]
    have hv : (X i.castSucc + Y i).2 = (Pi.single i 1 : V) := zero_add _
    rw [hv, map_add]
    dsimp only [P]
    ring
  -- Sum the shared covariance, then cancel the ground-state potential.
  have hground := (whittaker_values_ground_state n ψ hψ).2.2 z.2
  have hnum : (1 / 2 : ℝ) * ((∑ i : Fin (n + 1),
      fderiv ℝ (fun p => fderiv ℝ g p (X i.castSucc + Y i)) z (X i.castSucc + Y i)) +
      fderiv ℝ (fun p => fderiv ℝ g p e) z e) -
      (∑ i : Fin n, Real.exp (z.2 i.succ - z.2 i.castSucc)) * g z =
      ψ z.2 * ((1 / 2 : ℝ) * ((∑ j : Fin (n + 2),
        fderiv ℝ (fun p => fderiv ℝ f p (X j)) z (X j)) +
        ∑ i : Fin (n + 1), fderiv ℝ (fun p => fderiv ℝ f p (Y i)) z (Y i)) +
        ∑ i : Fin (n + 1), fderiv ℝ (fun p => fderiv ℝ f p (X i.castSucc)) z (Y i)) +
      ∑ i : Fin (n + 1), fderiv ℝ ψ z.2 (Pi.single i 1) *
        (fderiv ℝ f z (Y i) + fderiv ℝ f z (X i.castSucc)) := by
    simp_rw [hshared]
    rw [hlast, Fin.sum_univ_castSucc (f := fun j : Fin (n + 2) =>
      fderiv ℝ (fun p => fderiv ℝ f p (X j)) z (X j))]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, mul_assoc] at hground ⊢
    rw [sub_eq_zero.mp hground]
    dsimp only [g, e]
    ring
  change (_ - _) / ψ z.2 = _
  rw [hnum, add_div, mul_div_cancel_left₀ _ (ne_of_gt (hψ z.2).2.1)]
  congr 1
  dsimp only [γ]
  simp only [Finset.sum_div, div_mul_eq_mul_div]

/-- The common lower drivers and independent last scalar give a finite
quadratic moment for the full affine increment law. This certificate for
`runs/KM-TODA-SEMIGROUP-435/plan.md`, step 1, uses
`IsPreBrownianReal.hasLaw_eval` and the literal independent product in
`toda_row_lift_diffusion_generator`. -/
theorem toda_row_lift_affine_driver_second_moment (n : ℕ)
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun u w => w u) W.toMeasure) :
    let μ := (brownianInputLaw n W).prod W.toMeasure
    let Z := fun a : InputPaths n × C(ℝ≥0, ℝ) =>
      ((Fin.snoc (fun i => a.1 i 1) (a.2 1) : TodaState (n + 1)),
        (fun i => a.1 i 1 : TodaState n))
    Integrable (fun a => ‖Z a‖ ^ 2) μ ∧
      Integrable (fun x : TodaState (n + 1) × TodaState n => ‖x‖ ^ 2) (μ.map Z) := by
  intro μ Z
  have hscalar : MemLp (fun w : C(ℝ≥0, ℝ) => w 1) 2 W.toMeasure :=
    (hW.toIsPreBrownianReal.hasLaw_eval 1).memLp (memLp_id_gaussianReal 2)
  have hlower (i : Fin (n + 1)) :
      MemLp (fun a : InputPaths n × C(ℝ≥0, ℝ) => a.1 i 1) 2 μ := by
    have hm := (measurePreserving_eval (fun _ : Fin (n + 1) => W.toMeasure) i).hasLaw
    exact (hm.memLp_comp hscalar).comp_fst W.toMeasure
  have hlast : MemLp (fun a : InputPaths n × C(ℝ≥0, ℝ) => a.2 1) 2 μ :=
    hscalar.comp_snd (brownianInputLaw n W)
  have hupper : MemLp (fun a : InputPaths n × C(ℝ≥0, ℝ) =>
      (Fin.snoc (fun i => a.1 i 1) (a.2 1) : TodaState (n + 1))) 2 μ := by
    apply MemLp.of_eval
    intro j
    cases j using Fin.lastCases with
    | last => simpa only [Fin.snoc_last] using hlast
    | cast i => simpa only [Fin.snoc_castSucc] using hlower i
  have hZ : MemLp Z 2 μ := MemLp.of_fst_snd ⟨hupper, MemLp.of_eval hlower⟩
  have hi : Integrable (fun a => ‖Z a‖ ^ 2) μ := hZ.integrable_norm_pow (by decide)
  refine ⟨hi, ?_⟩
  exact (integrable_map_measure (by fun_prop)
    hZ.aestronglyMeasurable.aemeasurable).mpr hi

/-- Compact-uniform normalized Taylor error for the full shared and final
scalar Brownian driver law, with its moment certificate derived from `hW`.
This combines `toda_row_lift_compact_normalized_taylor` and
`toda_row_lift_affine_driver_second_moment` for step 1 of
`runs/KM-TODA-SEMIGROUP-435/plan.md` and the affine endpoint of
`toda_row_lift_diffusion_generator`. -/
theorem toda_row_lift_compact_brownian_taylor (n : ℕ)
    (ψ : TodaState n → ℝ) (hψ : ∀ y, whittaker_value n y (ψ y))
    (f : TodaState (n + 1) × TodaState n → ℝ)
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun u w => w u) W.toMeasure)
    (S : Set (TodaState (n + 1) × TodaState n)) (hS : IsCompact S)
    (ε : ℝ) (hε : 0 < ε) :
    let μ := (brownianInputLaw n W).prod W.toMeasure
    let Z := fun a : InputPaths n × C(ℝ≥0, ℝ) =>
      ((Fin.snoc (fun i => a.1 i 1) (a.2 1) : TodaState (n + 1)),
        (fun i => a.1 i 1 : TodaState n))
    let ν := μ.map Z
    let g := fun p : TodaState (n + 1) × TodaState n => ψ p.2 * f p
    ∃ δ : ℝ, 0 < δ ∧ ∀ s : ℝ, |s| < δ → ∀ z ∈ S,
      Integrable (fun x => (g (z + s • x) - g z - s * fderiv ℝ g z x -
        s ^ 2 * (1 / 2 : ℝ) * fderiv ℝ (fun p => fderiv ℝ g p x) z x) / ψ z.2) ν ∧
      |(∫ x, g (z + s • x) - g z - s * fderiv ℝ g z x -
        s ^ 2 * (1 / 2 : ℝ) * fderiv ℝ (fun p => fderiv ℝ g p x) z x ∂ν) / ψ z.2| ≤
          ε * s ^ 2 := by
  intro μ Z ν g
  exact toda_row_lift_compact_normalized_taylor n ψ hψ f hf hfc ν
    (toda_row_lift_affine_driver_second_moment n W hW).2 S hS ε hε

/-- Compact-test integrability for every compact start set and every elapsed
 time under the literal normalized lower density and independent scalar law.
 This is the integrability part of step 1 of
 `runs/KM-TODA-SEMIGROUP-435/plan.md`, obtained from
 `toda_row_lift_diffusion_generator`. -/
theorem toda_row_lift_compact_affine_integrable (n : ℕ) (ψ : TodaState n → ℝ)
    (hψ : ∀ y, whittaker_value n y (ψ y))
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun u w => w u) W.toMeasure) :
    let U := TodaState (n + 1)
    let V := TodaState n
    let E := U × V
    let R := fun (t : ℝ≥0) (y : V) (v : InputPaths n) =>
      Real.exp (-(∫ r : ℝ in 0..(t : ℝ), ∑ i : Fin n,
        Real.exp ((y i.succ + v i.succ r.toNNReal) -
          (y i.castSucc + v i.castSucc r.toNNReal)))) *
        ψ (fun i => y i + v i t) / ψ y
    let Q := fun t y => (brownianInputLaw n W).withDensity
      (fun v => ENNReal.ofReal (R t y v))
    let M := fun (t : ℝ≥0) (z : E) => (Q t z.2).prod W.toMeasure
    let H := fun (t : ℝ≥0) (z : E) (a : InputPaths n × C(ℝ≥0, ℝ)) =>
      (z.1 + (Fin.snoc (fun i => a.1 i t) (a.2 t) : U),
        ((fun i => z.2 i + a.1 i t) : V))
    ∀ (f : E → ℝ), ContDiff ℝ ∞ f → HasCompactSupport f →
      ∀ (S : Set E), IsCompact S → ∀ z ∈ S, ∀ t,
        Integrable (fun a => f (H t z a)) (M t z) := by
  intro U V E R Q M H f hf hfc S _ z _ t
  exact (toda_row_lift_diffusion_generator n ψ hψ W hW z f hf hfc).1 t

end PathLaws.Polymer.OCY
