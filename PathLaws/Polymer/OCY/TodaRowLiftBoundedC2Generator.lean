module
public import PathLaws.Polymer.OCY.TodaRowLiftGenerator
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.MeanValue
@[expose] public section
/-! # Bounded tests for the Toda row-lift transition -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ContDiff Topology
namespace PathLaws.Polymer.OCY

/-- The Markov kernel supplied by `exists_finite_start_toda_row_lift_generator`
integrates every bounded continuous test. -/
theorem toda_row_lift_bounded_test_integrable (n : ℕ)
    (P : ℝ≥0 → Kernel (TodaState (n + 1) × TodaState n)
      (TodaState (n + 1) × TodaState n))
    (hP : ∀ t, IsMarkovKernel (P t))
    (g : TodaState (n + 1) × TodaState n → ℝ) (hg : Continuous g)
    (C : ℝ) (hC : ∀ z, ‖g z‖ ≤ C) (t : ℝ≥0)
    (z : TodaState (n + 1) × TodaState n) : Integrable g (P t z) := by
  let := hP t
  exact Integrable.of_bound hg.aestronglyMeasurable C (ae_of_all _ hC)

/-- The localization bump used with `exists_finite_start_toda_row_lift_generator`
 is smooth, compactly supported, and flat to second order at the start. -/
theorem toda_row_lift_localization_bump (n : ℕ)
    (z : TodaState (n + 1) × TodaState n) (r : ℝ) (hr : 0 < r) :
    ∃ χ : TodaState (n + 1) × TodaState n → ℝ,
      ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧
      (∀ x, r ≤ dist x z → χ x = 0) ∧
      (∃ δ > 0, ∀ x, dist x z < δ → χ x = 1) ∧
      χ z = 1 ∧ fderiv ℝ χ z = 0 ∧
      ∀ v, fderiv ℝ (fun x => fderiv ℝ χ x v) z = 0 := by
  -- A bump with inner radius half its outer radius is constant near the start.
  let χ : ContDiffBump z := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  have he : (χ : _ → ℝ) =ᶠ[𝓝 z] (fun _ => 1) := χ.eventuallyEq_one
  refine ⟨χ, χ.contDiff, χ.hasCompactSupport, fun x => ⟨χ.nonneg, χ.le_one⟩,
    fun x hx => χ.zero_of_le_dist hx, ?_, he.self_of_nhds, ?_, ?_⟩
  · exact ⟨r / 2, half_pos hr, fun x hx => χ.one_of_mem_closedBall hx.le⟩
  · simpa only [fderiv_const_apply] using he.fderiv_eq (𝕜 := ℝ)
  · intro v
    have hd : (fun x => fderiv ℝ χ x v) =ᶠ[𝓝 z] (fun _ => (0 : ℝ)) := by
      filter_upwards [he.fderiv (𝕜 := ℝ)] with x hx
      simpa only [fderiv_const_apply, zero_apply] using congrFun (congrArg DFunLike.coe hx) v
    simpa only [fderiv_const_apply] using hd.fderiv_eq (𝕜 := ℝ)

/-- The squared displacement can be localized to a nonnegative smooth compact
test for `exists_finite_start_toda_row_lift_generator`. -/
theorem toda_row_lift_localized_squared_displacement (n : ℕ)
    (z : TodaState (n + 1) × TodaState n) :
    ∃ q : TodaState (n + 1) × TodaState n → ℝ,
      ContDiff ℝ ∞ q ∧ HasCompactSupport q ∧ (∀ x, 0 ≤ q x) ∧
      (∃ δ > 0, ∀ x, dist x z < δ →
        q x = (∑ i : Fin (n + 2), (x.1 i - z.1 i) ^ 2) +
          ∑ i : Fin (n + 1), (x.2 i - z.2 i) ^ 2) ∧ q z = 0 := by
  -- Multiply the coordinate squared displacement by a cutoff equal to one nearby.
  obtain ⟨χ, hχ, hχc, hχb, _, ⟨δ, hδ, hχone⟩, _, _, _⟩ :=
    toda_row_lift_localization_bump n z 1 zero_lt_one
  let s : TodaState (n + 1) × TodaState n → ℝ := fun x =>
    (∑ i : Fin (n + 2), (x.1 i - z.1 i) ^ 2) +
      ∑ i : Fin (n + 1), (x.2 i - z.2 i) ^ 2
  have hs : ContDiff ℝ ∞ s := by dsimp only [s]; fun_prop
  refine ⟨fun x => χ x * s x, hχ.mul hs, ?_, ?_, ?_, ?_⟩
  · exact hχc.mul_right
  · intro x
    apply mul_nonneg (hχb x).1
    dsimp only [s]
    exact add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  · exact ⟨δ, hδ, fun x hx => by change χ x * s x = s x; rw [hχone x hx, one_mul]⟩
  · simp only [s, sub_self, zero_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, Finset.sum_const_zero,
      add_zero, mul_zero]

/-- The smooth-test generator in `exists_finite_start_toda_row_lift_generator`
gives an escape cutoff whose expected defect is little-o of time. -/
theorem toda_row_lift_localization_limit (n : ℕ)
    (z : TodaState (n + 1) × TodaState n)
    (P : ℝ≥0 → Kernel (TodaState (n + 1) × TodaState n)
      (TodaState (n + 1) × TodaState n))
    (ψ : TodaState n → ℝ)
    (hgen : ∀ f : TodaState (n + 1) × TodaState n → ℝ,
      ContDiff ℝ ∞ f → HasCompactSupport f →
      (∀ t, Integrable f (P t z)) ∧
      Tendsto (fun t : ℝ => ((∫ p, f p ∂P t.toNNReal z) - f z) / t)
        (𝓝[>] (0 : ℝ)) (𝓝 ((1 / 2 : ℝ) * ((∑ j : Fin (n + 2),
          fderiv ℝ (fun p => fderiv ℝ f p ((Pi.single j 1, 0))) z (Pi.single j 1, 0)) +
          ∑ i : Fin (n + 1), fderiv ℝ (fun p => fderiv ℝ f p (0, Pi.single i 1)) z (0, Pi.single i 1)) +
          (∑ i : Fin (n + 1), fderiv ℝ (fun p => fderiv ℝ f p
            (Pi.single i.castSucc 1, 0)) z (0, Pi.single i 1)) +
          (∑ j : Fin (n + 2), ((Fin.snoc (fun i => Real.exp (z.1 i.succ - z.2 i)) 0 :
            TodaState (n + 1)) - (Fin.cons 0 (fun i => Real.exp (z.1 i.succ - z.2 i)) : TodaState (n + 1))) j *
              fderiv ℝ f z (Pi.single j 1, 0)) +
          ∑ i : Fin (n + 1), (fderiv ℝ ψ z.2 (Pi.single i 1) / ψ z.2) *
            (fderiv ℝ f z (0, Pi.single i 1) + fderiv ℝ f z (Pi.single i.castSucc 1, 0)))))
    (r : ℝ) (hr : 0 < r) :
    ∃ χ : TodaState (n + 1) × TodaState n → ℝ,
      ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧
      (∀ x, r ≤ dist x z → χ x = 0) ∧
      (∀ t, Integrable χ (P t z)) ∧
      Tendsto (fun t : ℝ => (1 - ∫ p, χ p ∂P t.toNNReal z) / t)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  obtain ⟨χ, hc, hcompact, hb, hs, _, hz, hd, hdd⟩ := toda_row_lift_localization_bump n z r hr
  refine ⟨χ, hc, hcompact, hb, hs, (hgen χ hc hcompact).1, ?_⟩
  -- Both orders of directional derivatives vanish, hence so does its generator.
  have h := (hgen χ hc hcompact).2
  simp only [hd, zero_apply, hdd, mul_zero, add_zero, Finset.sum_const_zero] at h
  rw [hz] at h
  have hneg := h.neg
  convert hneg using 1
  · funext t; ring
  · simp only [neg_zero]

/-- For the Markov law in `exists_finite_start_toda_row_lift_generator`,
a bounded error vanishing near the start is controlled by the cutoff defect.
Both integrals used in the estimate are integrable. -/
theorem toda_row_lift_cutoff_error_bound (n : ℕ)
    (P : Kernel (TodaState (n + 1) × TodaState n)
      (TodaState (n + 1) × TodaState n)) (hP : IsMarkovKernel P)
    (z : TodaState (n + 1) × TodaState n) (r : ℝ)
    (χ g : TodaState (n + 1) × TodaState n → ℝ)
    (hχ : Continuous χ) (hχb : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1)
    (hχs : ∀ x, r ≤ dist x z → χ x = 0)
    (hg : Continuous g) (C : ℝ) (hC : 0 ≤ C)
    (hgb : ∀ x, ‖g x‖ ≤ C) (hgz : ∀ x, dist x z < r → g x = 0) :
    Integrable g (P z) ∧ Integrable χ (P z) ∧
      |∫ x, g x ∂P z| ≤ C * (1 - ∫ x, χ x ∂P z) := by
  let := hP
  have hgi : Integrable g (P z) :=
    Integrable.of_bound hg.aestronglyMeasurable C (ae_of_all _ hgb)
  have hχi : Integrable χ (P z) :=
    Integrable.of_bound hχ.aestronglyMeasurable 1 (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hχb x).1]
      exact (hχb x).2)
  refine ⟨hgi, hχi, ?_⟩
  -- Inside the neighborhood the error is zero; outside, the cutoff is zero.
  have hdom : ∀ x, ‖g x‖ ≤ C * (1 - χ x) := by
    intro x
    by_cases hx : dist x z < r
    · rw [hgz x hx, norm_zero]
      exact mul_nonneg hC (sub_nonneg.mpr (hχb x).2)
    · rw [hχs x (le_of_not_gt hx), sub_zero, mul_one]
      exact hgb x
  -- Integrating this pointwise bound converts the majorant to the defect.
  calc
    |∫ x, g x ∂P z| = ‖∫ x, g x ∂P z‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ x, ‖g x‖ ∂P z := norm_integral_le_integral_norm g
    _ ≤ ∫ x, C * (1 - χ x) ∂P z :=
      integral_mono hgi.norm (((integrable_const 1).sub hχi).const_mul C) hdom
    _ = C * (1 - ∫ x, χ x ∂P z) := by
      rw [integral_const_mul, integral_sub (integrable_const 1) hχi]
      simp only [integral_const, probReal_univ, one_smul]

/-- For the law supplied by `exists_finite_start_toda_row_lift_generator`,
the cutoff defect from `toda_row_lift_localization_limit` makes every bounded
continuous error vanishing near the start negligible to first order. -/
theorem toda_row_lift_cutoff_error_limit (n : ℕ)
    (P : ℝ≥0 → Kernel (TodaState (n + 1) × TodaState n)
      (TodaState (n + 1) × TodaState n)) (hP : ∀ t, IsMarkovKernel (P t))
    (z : TodaState (n + 1) × TodaState n) (r : ℝ)
    (χ g : TodaState (n + 1) × TodaState n → ℝ)
    (hχ : Continuous χ) (hχb : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1)
    (hχs : ∀ x, r ≤ dist x z → χ x = 0)
    (hg : Continuous g) (C : ℝ) (hC : 0 ≤ C)
    (hgb : ∀ x, ‖g x‖ ≤ C) (hgz : ∀ x, dist x z < r → g x = 0)
    (hlim : Tendsto (fun t : ℝ => (1 - ∫ x, χ x ∂P t.toNNReal z) / t)
      (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    (∀ t, Integrable g (P t z) ∧ Integrable χ (P t z)) ∧
    Tendsto (fun t : ℝ => (∫ x, g x ∂P t.toNNReal z) / t)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  -- Apply the probability-law estimate at each time, retaining integrability.
  have hb := fun t => toda_row_lift_cutoff_error_bound n (P t) (hP t) z r χ g
    hχ hχb hχs hg C hC hgb hgz
  refine ⟨fun t => ⟨(hb t).1, (hb t).2.1⟩, ?_⟩
  -- For positive times, divide the error bound by time and squeeze its norm.
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (g := fun t : ℝ =>
    C * ((1 - ∫ x, χ x ∂P t.toNNReal z) / t))
    (Eventually.of_forall fun _ => norm_nonneg _)
  · filter_upwards [self_mem_nhdsWithin] with t ht
    have htpos : 0 < t := ht
    rw [norm_div, Real.norm_eq_abs t, abs_of_pos htpos, Real.norm_eq_abs]
    calc
      |∫ x, g x ∂P t.toNNReal z| / t ≤
          (C * (1 - ∫ x, χ x ∂P t.toNNReal z)) / t :=
        div_le_div_of_nonneg_right (hb t.toNNReal).2.2 htpos.le
      _ = C * ((1 - ∫ x, χ x ∂P t.toNNReal z) / t) := mul_div_assoc _ _ _
  · simpa only [mul_zero] using hlim.const_mul C

/-- A quadratic jet admits a smooth compactly supported representative, using
the localization bump from `toda_row_lift_localization_bump`. This is a
localization helper for O'Connell §8 and
`exists_finite_start_toda_row_lift_generator`. -/
theorem toda_row_lift_compact_quadratic (n : ℕ)
    (z : TodaState (n + 1) × TodaState n) (a : ℝ)
    (L : (TodaState (n + 1) × TodaState n) →L[ℝ] ℝ)
    (B : (TodaState (n + 1) × TodaState n) →L[ℝ]
      (TodaState (n + 1) × TodaState n) →L[ℝ] ℝ) :
    ∃ f : TodaState (n + 1) × TodaState n → ℝ,
      ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
      ∃ δ > 0, ∀ x, dist x z < δ →
        f x = a + L (x - z) + (1 / 2 : ℝ) * B (x - z) (x - z) := by
  obtain ⟨χ, hχ, hχc, _, _, ⟨δ, hδ, hχone⟩, _, _, _⟩ :=
    toda_row_lift_localization_bump n z 1 zero_lt_one
  let p : TodaState (n + 1) × TodaState n → ℝ := fun x =>
    a + L (x - z) + (1 / 2 : ℝ) * B (x - z) (x - z)
  have hp : ContDiff ℝ ∞ p := by dsimp only [p]; fun_prop
  refine ⟨fun x => χ x * p x, hχ.mul hp, hχc.mul_right, δ, hδ, ?_⟩
  intro x hx; change χ x * p x = p x; rw [hχone x hx, one_mul]

-- Differentiate the polynomial globally before transferring its jet to the
-- compact representative.
private theorem quadratic_jet_first {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (z p : E) (a : ℝ) (L : E →L[ℝ] ℝ) (B : E →L[ℝ] E →L[ℝ] ℝ) (h : E) :
    fderiv ℝ (fun x => a + L (x - z) + (1 / 2 : ℝ) * B (x - z) (x - z)) p h =
      L h + (1 / 2 : ℝ) * (B h (p - z) + B (p - z) h) := by
  have hd : HasFDerivAt (fun x : E => x - z) (ContinuousLinearMap.id ℝ E) p := by
    simpa using (hasFDerivAt_id p).sub_const z
  have hb := (B.hasFDerivAt.comp p hd).clm_apply hd
  have hl := L.hasFDerivAt.comp p hd
  have ht := ((hasFDerivAt_const a p).add hl).add (hb.const_mul (1 / 2 : ℝ))
  change HasFDerivAt (fun x => a + L (x - z) + (1 / 2 : ℝ) * B (x - z) (x - z)) _ p at ht
  rw [ht.fderiv]
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.flip_apply, smul_apply, zero_add, smul_eq_mul, Function.comp_apply]
  ring
private theorem quadratic_jet_second {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (z : E) (a : ℝ) (L : E →L[ℝ] ℝ) (B : E →L[ℝ] E →L[ℝ] ℝ) (h k : E) :
    fderiv ℝ (fun p => fderiv ℝ
      (fun x => a + L (x - z) + (1 / 2 : ℝ) * B (x - z) (x - z)) p h) z k =
      (1 / 2 : ℝ) * (B h k + B k h) := by
  -- The first derivative is affine, so its derivative is the symmetrized form.
  have hd : HasFDerivAt (fun x : E => x - z) (ContinuousLinearMap.id ℝ E) z := by
    simpa using (hasFDerivAt_id z).sub_const z
  have h₁ := (B h).hasFDerivAt.comp z hd
  have h₂ := (B.flip h).hasFDerivAt.comp z hd
  have ht := (hasFDerivAt_const (L h) z).add ((h₁.add h₂).const_mul (1 / 2 : ℝ))
  have he : (fun p => fderiv ℝ
      (fun x => a + L (x - z) + (1 / 2 : ℝ) * B (x - z) (x - z)) p h) =
      (fun p => L h + (1 / 2 : ℝ) * (B h (p-z) + B (p-z) h)) := by
    funext p
    exact quadratic_jet_first z p a L B h
  rw [he]
  change HasFDerivAt (fun p => L h + (1 / 2 : ℝ) * (B h (p-z) + B (p-z) h)) _ z at ht
  rw [ht.fderiv]
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.flip_apply, smul_apply, zero_add, smul_eq_mul]
private theorem quadratic_jet_of_eventuallyEq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (z : E) (a : ℝ) (L : E →L[ℝ] ℝ)
    (B : E →L[ℝ] E →L[ℝ] ℝ) (f : E → ℝ) (hf : f =ᶠ[𝓝 z]
      (fun x => a + L (x - z) + (1 / 2 : ℝ) * B (x - z) (x - z))) :
    f z = a ∧ fderiv ℝ f z = L ∧
    ∀ h k, fderiv ℝ (fun p => fderiv ℝ f p h) z k =
      (1 / 2 : ℝ) * (B h k + B k h) := by
  -- Equality near the start transfers values and derivatives to the polynomial.
  have hz := hf.self_of_nhds
  have hd := hf.fderiv (𝕜 := ℝ)
  refine ⟨?_, ?_, ?_⟩
  · simpa only [sub_self, map_zero, mul_zero, add_zero] using hz
  · ext h
    have hh := congrFun (congrArg DFunLike.coe hd.self_of_nhds) h
    rw [quadratic_jet_first] at hh
    simpa only [sub_self, map_zero, zero_apply, mul_zero, add_zero] using hh
  · intro h k
    -- Apply derivative congruence again to the directional first derivatives.
    have hh : (fun p => fderiv ℝ f p h) =ᶠ[𝓝 z]
        (fun p => fderiv ℝ
          (fun x => a + L (x - z) + (1 / 2 : ℝ) * B (x - z) (x - z)) p h) := by
      filter_upwards [hd] with p hp
      exact congrFun (congrArg DFunLike.coe hp) h
    rw [hh.fderiv_eq (𝕜 := ℝ)]
    exact quadratic_jet_second z a L B h k

/-- The compact representative from `toda_row_lift_compact_quadratic` can be
chosen with the same value, gradient and second directional derivatives as a
twice continuously differentiable test at the start. This is a localization
helper for O'Connell §8 and `exists_finite_start_toda_row_lift_generator`. -/
theorem toda_row_lift_compact_matching_jet (n : ℕ)
    (z : TodaState (n + 1) × TodaState n)
    (g : TodaState (n + 1) × TodaState n → ℝ) (hg : ContDiff ℝ 2 g) :
    ∃ f : TodaState (n + 1) × TodaState n → ℝ,
      ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ f z = g z ∧
      fderiv ℝ f z = fderiv ℝ g z ∧
      ∀ h k, fderiv ℝ (fun p => fderiv ℝ f p h) z k =
        fderiv ℝ (fun p => fderiv ℝ g p h) z k := by
  let L := fderiv ℝ g z
  let B := fderiv ℝ (fderiv ℝ g) z
  -- Localize the full quadratic jet and transfer derivatives from the polynomial.
  obtain ⟨f, hf, hc, δ, hδ, hlocal⟩ := toda_row_lift_compact_quadratic n z (g z) L B
  have he : f =ᶠ[𝓝 z] (fun x => g z + L (x - z) + (1 / 2 : ℝ) * B (x - z) (x - z)) := by
    filter_upwards [Metric.ball_mem_nhds z hδ] with x hx
    exact hlocal x hx
  have hj := quadratic_jet_of_eventuallyEq z (g z) L B f he
  refine ⟨f, hf, hc, hj.1, hj.2.1, ?_⟩
  intro h k
  rw [hj.2.2 h k]
  -- C² regularity gives symmetry, identifying the symmetrized Hessian with B.
  have hd : DifferentiableAt ℝ (fderiv ℝ g) z := by
    have hd1 : ContDiffAt ℝ 1 (fderiv ℝ g) z := hg.contDiffAt.fderiv_right (by norm_num)
    exact hd1.differentiableAt (by norm_num)
  have hs : B h k = B k h := by
    exact hg.contDiffAt.isSymmSndFDerivAt (by norm_num) h k
  have hk : fderiv ℝ (fun p => fderiv ℝ g p h) z k = B k h := by
    rw [fderiv_clm_apply hd (differentiableAt_const h)]
    simp [B]
  rw [hk, hs]
  ring
private theorem small_remainder {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (R : E → ℝ) (hR : ContDiff ℝ 2 R) (z : E)
    (hz : R z = 0) (hd : fderiv ℝ R z = 0)
    (hdd : fderiv ℝ (fderiv ℝ R) z = 0) (ε : ℝ) (hε : 0 < ε) :
    ∃ r > 0, ∀ x, dist x z < r → ‖R x‖ ≤ ε * ‖x - z‖ ^ 2 := by
  -- Continuity of the Hessian makes its operator norm small on a ball.
  have hD : ContDiff ℝ 1 (fderiv ℝ R) := hR.fderiv_right (by norm_num)
  have he : ∀ᶠ x in 𝓝 z, ‖fderiv ℝ (fderiv ℝ R) x‖ < ε := by
    have hh := ((hD.continuous_fderiv (by norm_num)).continuousAt (x := z)).norm.tendsto
    rw [hdd, norm_zero] at hh
    exact hh.eventually (gt_mem_nhds hε)
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff.mp he
  refine ⟨r, hr, ?_⟩; intro x hx
  -- On the smaller closed ball, the first mean-value bound controls the gradient.
  have hg (y : E) (hy : y ∈ Metric.closedBall z ‖x - z‖) :
      ‖fderiv ℝ R y‖ ≤ ε * ‖x - z‖ := by
    have hy' : dist y z < r := lt_of_le_of_lt hy (by simpa [dist_eq_norm] using hx)
    have H := (convex_ball z r).norm_image_sub_le_of_norm_fderiv_le
      (fun p _ => hD.differentiable (by norm_num) p)
      (fun p hp => (hb hp).le) (Metric.mem_ball_self hr) hy'
    rw [hd, sub_zero] at H
    exact H.trans (mul_le_mul_of_nonneg_left (by simpa [dist_eq_norm] using hy) hε.le)
  -- A second mean-value bound integrates the gradient estimate back to R.
  have H := (convex_closedBall z ‖x - z‖).norm_image_sub_le_of_norm_fderiv_le
    (fun p _ => hR.differentiable (by norm_num) p) hg
    (Metric.mem_closedBall_self (norm_nonneg _)) (show x ∈ Metric.closedBall z ‖x - z‖ by simp [dist_eq_norm])
  rw [hz, sub_zero] at H
  simpa only [pow_two, mul_assoc] using H
private theorem displacement_bound (n : ℕ) (x z : TodaState (n + 1) × TodaState n) :
    ‖x - z‖ ^ 2 ≤ (∑ i, (x.1 i - z.1 i) ^ 2) + ∑ i, (x.2 i - z.2 i) ^ 2 := by
  -- Each coordinate square is bounded by its sum; the product norm is a maximum.
  let s := (∑ i, (x.1 i - z.1 i) ^ 2) + ∑ i, (x.2 i - z.2 i) ^ 2
  have hs : 0 ≤ s := add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  suffices ‖x - z‖ ≤ Real.sqrt s by
    exact (pow_le_pow_left₀ (norm_nonneg _) this 2).trans_eq (Real.sq_sqrt hs)
  apply norm_prod_le_iff.mpr; constructor <;> apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg s)).mpr
  · intro i
    apply (Real.le_sqrt (norm_nonneg _) hs).mpr
    simp only [Real.norm_eq_abs, sq_abs]
    exact (Finset.single_le_sum (fun j _ => sq_nonneg (x.1 j - z.1 j)) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  · intro i
    apply (Real.le_sqrt (norm_nonneg _) hs).mpr
    simp only [Real.norm_eq_abs, sq_abs]
    exact (Finset.single_le_sum (fun j _ => sq_nonneg (x.2 j - z.2 j)) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => sq_nonneg _))

private theorem remainder_limit (n : ℕ) (z : TodaState (n + 1) × TodaState n)
    (P : ℝ≥0 → Kernel (TodaState (n + 1) × TodaState n) (TodaState (n + 1) × TodaState n))
    (hP : ∀ t, IsMarkovKernel (P t))
    (hc : ∀ q, ContDiff ℝ ∞ q → HasCompactSupport q → ∃ a : ℝ,
      (∀ t, Integrable q (P t z)) ∧ Tendsto (fun t : ℝ => ((∫ x, q x ∂P t.toNNReal z)-q z)/t) (𝓝[>] 0) (𝓝 a))
    (he : ∀ g, Continuous g → (∃ C : ℝ, ∀ x, ‖g x‖ ≤ C) →
      (∃ r > 0, ∀ x, dist x z < r → g x = 0) →
      (∀ t, Integrable g (P t z)) ∧ Tendsto (fun t : ℝ => (∫ x, g x ∂P t.toNNReal z)/t) (𝓝[>] 0) (𝓝 0))
    (R : TodaState (n + 1) × TodaState n → ℝ) (hR : ContDiff ℝ 2 R)
    (C : ℝ) (hC : ∀ x, ‖R x‖ ≤ C) (hz : R z = 0) (hd : fderiv ℝ R z = 0)
    (hdd : fderiv ℝ (fderiv ℝ R) z = 0) :
    (∀ t, Integrable R (P t z)) ∧ Tendsto (fun t : ℝ => (∫ x, R x ∂P t.toNNReal z)/t) (𝓝[>] 0) (𝓝 0) := by
  -- The localized squared displacement has expectation of order time.
  obtain ⟨q, hq, hqc, hqn, ⟨δ, hδ, hqeq⟩, hqz⟩ := toda_row_lift_localized_squared_displacement n z
  obtain ⟨a, hqi, ha⟩ := hc q hq hqc
  simp only [hqz, sub_zero] at ha
  have hA : 0 < |a| + 1 := by positivity
  have hqbound := ha.eventually (gt_mem_nhds (show a < |a| + 1 by linarith [le_abs_self a]))
  refine ⟨fun t => toda_row_lift_bounded_test_integrable n P hP R hR.continuous C hC t z, ?_⟩
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let η := ε / (2 * (|a| + 1))
  have hη : 0 < η := div_pos hε (mul_pos (by norm_num) hA)
  obtain ⟨r, hr, hlocal⟩ := small_remainder R hR z hz hd hdd η hη
  -- A second cutoff splits R into a small quadratic part and a bounded far part.
  obtain ⟨χ, hχ, _, hχb, hχs, ⟨ρ, hρ, hχone⟩, _, _, _⟩ :=
    toda_row_lift_localization_bump n z (min r δ / 2) (half_pos (lt_min hr hδ))
  let N := fun x => χ x * R x
  let G := fun x => R x - N x
  have hN : Continuous N := hχ.continuous.mul hR.continuous
  have hNle (x) : ‖N x‖ ≤ ‖R x‖ := by
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hχb x).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (hχb x).2
  have hNb (x) : ‖N x‖ ≤ C := (hNle x).trans (hC x)
  have hG := he G (hR.continuous.sub hN) ⟨2 * C, fun x =>
    (norm_sub_le _ _).trans (by linarith [hC x, hNb x])⟩ ⟨ρ, hρ, fun x hx => by
      dsimp [G, N]; rw [hχone x hx, one_mul, sub_self]⟩
  have hNi (t) := toda_row_lift_bounded_test_integrable n P hP N hN C hNb t z
  have hRi (t) := toda_row_lift_bounded_test_integrable n P hP R hR.continuous C hC t z
  have hdom (x) : ‖N x‖ ≤ η * q x := by -- Use local control inside and the zero cutoff outside.
    by_cases hx : dist x z < min r δ
    · calc
        ‖N x‖ ≤ ‖R x‖ := hNle x
        _ ≤ η * ‖x - z‖ ^ 2 := hlocal x (lt_of_lt_of_le hx (min_le_left _ _))
        _ ≤ η * q x := by rw [hqeq x (lt_of_lt_of_le hx (min_le_right _ _))]; exact mul_le_mul_of_nonneg_left (displacement_bound n x z) hη.le
    · simp only [N, hχs x ((half_le_self (lt_min hr hδ).le).trans (le_of_not_gt hx)), zero_mul, norm_zero]
      exact mul_nonneg hη.le (hqn x)
  -- Divide the integral domination by positive time and let epsilon shrink.
  have hsmall := hG.2.norm.eventually (gt_mem_nhds (show ‖(0 : ℝ)‖ < ε / 2 by simpa using half_pos hε))
  filter_upwards [hqbound, hsmall, self_mem_nhdsWithin] with t ht htG htpos
  have ht0 : 0 < t := htpos
  have hnear : ‖(∫ x, N x ∂P t.toNNReal z)/t‖ ≤ ε / 2 := by -- Integrate the quadratic domination.
    rw [norm_div, Real.norm_eq_abs t, abs_of_pos ht0]
    calc
      ‖∫ x, N x ∂P t.toNNReal z‖ / t ≤ (∫ x, ‖N x‖ ∂P t.toNNReal z)/t :=
        div_le_div_of_nonneg_right (norm_integral_le_integral_norm _) ht0.le
      _ ≤ (∫ x, η * q x ∂P t.toNNReal z)/t :=
        div_le_div_of_nonneg_right (integral_mono (hNi _).norm ((hqi _).const_mul η) hdom) ht0.le
      _ = η * ((∫ x, q x ∂P t.toNNReal z)/t) := by rw [integral_const_mul, mul_div_assoc]
      _ ≤ η * (|a| + 1) := mul_le_mul_of_nonneg_left ht.le hη.le
      _ = ε / 2 := by dsimp [η]; field_simp
  have hsplit : (∫ x, R x ∂P t.toNNReal z)/t =
      (∫ x, N x ∂P t.toNNReal z)/t + (∫ x, G x ∂P t.toNNReal z)/t := by
    rw [show G = (fun x => R x - N x) from rfl, integral_sub (hRi _) (hNi _)]
    ring
  rw [dist_eq_norm, sub_zero, hsplit]
  exact (norm_add_le _ _).trans_lt (by linarith)
open RowLiftAux
/-- O’Connell, Section 8: the actual transition and Whittaker witnesses from
`exists_finite_start_toda_row_lift_generator` have the same right generator
on bounded C² tests, including both actual-law integrability conclusions. -/
theorem exists_finite_start_toda_row_lift_bounded_c2_generator (n : ℕ) :
    let U := TodaState (n + 1)
    let V := TodaState n
    let A := fun t : ℝ≥0 => C(Iic t, EuclideanSpace ℝ (Fin (n + 1)))
    let B := fun t : ℝ≥0 => C(Iic t, ℝ)
    let F := Classical.choose (exists_toda_row_lift_path n)
    ∃ ψ : V → ℝ, ContDiff ℝ ∞ ψ ∧ (∀ y, whittaker_value n y (ψ y)) ∧
      ∀ W : ProbabilityMeasure C(ℝ≥0, ℝ),
        IsBrownianReal (fun u w => w u) W.toMeasure →
        let R := fun (t : ℝ≥0) (y : V) (v : InputPaths n) =>
          Real.exp (-(∫ r : ℝ in 0..(t : ℝ), ∑ i : Fin n,
            Real.exp ((y i.succ + v i.succ r.toNNReal) -
              (y i.castSucc + v i.castSucc r.toNNReal)))) *
            ψ (fun i => y i + v i t) / ψ y
        (∀ (y : V) (t : ℝ≥0),
          (∀ v : InputPaths n,
            Integrable (fun u : Iic t => ∑ i : Fin n,
              Real.exp ((y i.succ + v i.succ u.1) -
                (y i.castSucc + v i.castSucc u.1))) (occupationTimeMeasure t) ∧
            IntervalIntegrable (fun r : ℝ => ∑ i : Fin n,
              Real.exp ((y i.succ + v i.succ r.toNNReal) -
                (y i.castSucc + v i.castSucc r.toNNReal))) volume 0 (t : ℝ)) ∧
          (∀ v, 0 < R t y v) ∧ Integrable (R t y) (brownianInputLaw n W) ∧
          (∫ v, R t y v ∂brownianInputLaw n W) = 1) ∧
        ∃ K : ℝ≥0 → Kernel V V, is_conservative_transition_semigroup n K ∧
          (∀ t y, K t y = ((brownianInputLaw n W).withDensity
            (fun v => ENNReal.ofReal (R t y v))).map (fun v => fun i => y i + v i t)) ∧
          let Q := fun t y => (brownianInputLaw n W).withDensity (fun v => ENNReal.ofReal (R t y v))
          let S := fun (s t : ℝ≥0) (y : V) (v : InputPaths n) =>
            (⟨fun u => WithLp.toLp 2 (fun i => y i + v i (s + u.1)),
              (PiLp.continuous_toLp 2 (fun _ : Fin (n + 1) => ℝ)).comp
                (continuous_pi fun i => continuous_const.add
                  ((v i).continuous.comp (continuous_const.add continuous_subtype_val)))⟩ : A t)
          let e := fun (t : ℝ≥0) (p : A t) => fun i => p ⟨t, (show (t : ℝ≥0) ≤ t from le_rfl)⟩ i
          let μ := fun t => W.toMeasure.map (scalarArc 0 t)
          let M := fun (t : ℝ≥0) (z : U × V) => (Q t z.2).prod W.toMeasure
          let T := fun (t : ℝ≥0) (z : U × V) (input : InputPaths n × C(ℝ≥0, ℝ)) =>
            (F t z.1 (S 0 t z.2 input.1) (scalarArc 0 t input.2) ⟨t, (show (t : ℝ≥0) ≤ t from le_rfl)⟩,
              e t (S 0 t z.2 input.1))
          ∃ L : (t : ℝ≥0) → Kernel V (A t),
            (∀ t, IsMarkovKernel (L t)) ∧
            (∀ t y, L t y = (Q t y).map (S 0 t y)) ∧
            (∀ t y, (L t y).map (e t) = K t y) ∧
            ∃ P : ℝ≥0 → Kernel (U × V) (U × V),
              (∀ t, IsMarkovKernel (P t)) ∧ P 0 = Kernel.id ∧
              (∀ s q, P (s + q) = Kernel.comp (P q) (P s)) ∧
              (∀ t z, P t z = ((L t z.2).prod (μ t)).map
                (fun pw => (F t z.1 pw.1 pw.2 ⟨t, (show (t : ℝ≥0) ≤ t from le_rfl)⟩, e t pw.1))) ∧
              (∀ t z, (M t z).map (T t z) = P t z ∧ (P t z).map Prod.snd = K t z.2) ∧
              (∀ (s q : ℝ≥0) (z : U × V),
                let O := fun input : InputPaths n × C(ℝ≥0, ℝ) => (S 0 s z.2 input.1, scalarArc 0 s input.2)
                let I := fun input : InputPaths n × C(ℝ≥0, ℝ) => (S s q z.2 input.1, scalarArc s q input.2)
                let Z := fun o : A s × B s => (F s z.1 o.1 o.2 ⟨s, (show (s : ℝ≥0) ≤ s from le_rfl)⟩, e s o.1)
                ∃ D : Kernel (A s × B s) (A q × B q), IsMarkovKernel D ∧
                  (∀ o, D o = (L q (e s o.1)).prod (μ q)) ∧
                  (M (s + q) z).map (fun input => (O input, I input)) = ((M s z).map O) ⊗ₘ D ∧
                  (M (s + q) z).map O = (M s z).map O ∧
                  (∀ input : InputPaths n × C(ℝ≥0, ℝ),
                    (F (s + q) z.1 (S 0 (s + q) z.2 input.1) (scalarArc 0 (s + q) input.2)
                      ⟨s, (show s ≤ s + q from le_self_add)⟩,
                    fun i => S 0 (s + q) z.2 input.1
                      ⟨s, (show s ≤ s + q from le_self_add)⟩ i) = Z (O input)) ∧
                  ∃ hZ : Measurable Z,
                    (M (s + q) z).map (fun input => (O input, T (s + q) z input)) =
                      ((M s z).map O) ⊗ₘ ((P q).comap Z hZ)) ∧
              let b := fun (z : U × V) (i : Fin (n + 1)) => Real.exp (z.1 i.succ - z.2 i)
              let d : U × V → U := fun z => (Fin.snoc (b z) 0 : U) - Fin.cons 0 (b z)
              let H := fun (t : ℝ≥0) (z : U × V) (a : InputPaths n × C(ℝ≥0, ℝ)) =>
                (z.1 + (Fin.snoc (fun i => a.1 i t) (a.2 t) : U), ((fun i => z.2 i + a.1 i t) : V))
              let X := fun j : Fin (n + 2) => ((Pi.single j 1 : U), (0 : V))
              let Y := fun i : Fin (n + 1) => ((0 : U), (Pi.single i 1 : V))
              let γ := fun (y : V) (i : Fin (n + 1)) => fderiv ℝ ψ y (Pi.single i 1) / ψ y
              ∀ (z : U × V) (f : U × V → ℝ), ContDiff ℝ 2 f → (∃ C : ℝ, ∀ p, ‖f p‖ ≤ C) →
                (∀ t, Integrable f (P t z) ∧ Integrable (fun a => f (H t z a)) (M t z)) ∧
                Tendsto (fun t : ℝ => ((∫ p, f p ∂P t.toNNReal z) - f z) / t)
                  (𝓝[>] (0 : ℝ)) (𝓝 ((1 / 2 : ℝ) * ((∑ j : Fin (n + 2),
                    fderiv ℝ (fun p => fderiv ℝ f p (X j)) z (X j)) +
                    ∑ i : Fin (n + 1), fderiv ℝ (fun p => fderiv ℝ f p (Y i)) z (Y i)) +
                    (∑ i : Fin (n + 1), fderiv ℝ (fun p => fderiv ℝ f p (X i.castSucc)) z (Y i)) +
                    (∑ j : Fin (n + 2), d z j * fderiv ℝ f z (X j)) +
                    ∑ i : Fin (n + 1), γ z.2 i *
                      (fderiv ℝ f z (Y i) + fderiv ℝ f z (X i.castSucc)))) := by
  classical
  intro U V A B F
  -- Retain all Whittaker, transition, density and restart witnesses.
  obtain ⟨ψ, hs, hψ, htrans⟩ := exists_finite_start_toda_row_lift_generator n
  refine ⟨ψ, hs, hψ, ?_⟩
  intro W hW R
  obtain ⟨hcert, K, hsem, hK, hrest⟩ := htrans W hW
  refine ⟨hcert, K, hsem, hK, ?_⟩
  intro Q S e μ M T
  obtain ⟨L, hL, hLS, hLe, P, hP, hP₀, hPcomp, hPf, hterm, hpast, hgen⟩ := hrest
  refine ⟨L, hL, hLS, hLe, P, hP, hP₀, hPcomp, hPf, hterm, hpast, ?_⟩
  intro b d H X Y γ z g hg hgb
  obtain ⟨C, hC⟩ := hgb
  -- Bounded tests are integrable under both actual probability laws.
  have hQ (t : ℝ≥0) (y : V) : IsProbabilityMeasure (Q t y) := by -- Normalize the retained density.
    constructor
    change (brownianInputLaw n W).withDensity (fun v => ENNReal.ofReal (R t y v)) univ = 1
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (hcert y t).2.2.1
        (ae_of_all _ fun v => ((hcert y t).2.1 v).le),
      (hcert y t).2.2.2, ENNReal.ofReal_one]
  have hH (t : ℝ≥0) : Continuous (H t z) := by
    apply Continuous.prodMk
    · apply continuous_const.add
      apply continuous_pi
      intro j
      cases j using Fin.lastCases with
      | last => simpa only [Fin.snoc_last, Function.comp_def] using
          ((continuous_eval_const t).comp (continuous_snd : Continuous
            (Prod.snd : InputPaths n × C(ℝ≥0, ℝ) → _)))
      | cast i => simpa only [Fin.snoc_castSucc, Function.comp_def] using
          ((continuous_eval_const t).comp ((continuous_apply i).comp
            (continuous_fst : Continuous (Prod.fst : InputPaths n × C(ℝ≥0, ℝ) → _))))
    · exact continuous_pi fun i => continuous_const.add (by fun_prop)
  have hgi (t) := toda_row_lift_bounded_test_integrable n P hP g hg.continuous C hC t z
  refine ⟨fun t => ⟨hgi t, ?_⟩, ?_⟩
  · let := hQ t z.2
    exact Integrable.of_bound (hg.continuous.comp (hH t)).aestronglyMeasurable C
      (ae_of_all _ fun x => hC _)
  -- Subtract the verified compact representative with exactly matching jets.
  obtain ⟨f, hf, hfc, hfz, hfd, hfdd⟩ := toda_row_lift_compact_matching_jet n z g hg
  let E := fun x => g x - f x
  have hf2 : ContDiff ℝ 2 f := hf.of_le (by norm_num)
  have hE : ContDiff ℝ 2 E := hg.sub hf2
  have hEd : fderiv ℝ E = fun x => fderiv ℝ g x - fderiv ℝ f x := by
    funext x
    exact fderiv_sub (hg.differentiable (by norm_num) x) (hf.differentiable (by norm_num) x)
  have hEz : E z = 0 := sub_eq_zero.mpr hfz.symm
  have hEdz : fderiv ℝ E z = 0 := by simp only [hEd, hfd, sub_self]
  have hEdd : fderiv ℝ (fderiv ℝ E) z = 0 := by
    -- Matching directional derivatives annihilate the full Hessian.
    apply ContinuousLinearMap.ext
    intro k
    apply ContinuousLinearMap.ext
    intro h
    have hD : DifferentiableAt ℝ (fderiv ℝ E) z :=
      (hE.fderiv_right (show (1 : ℕ∞ω) + 1 ≤ 2 by norm_num)).differentiable (by norm_num) z
    have hdir : (fun p => fderiv ℝ E p h) =
        (fun p => fderiv ℝ g p h - fderiv ℝ f p h) := by simp only [hEd, sub_apply]
    have hgD := ((hg.fderiv_right (show (1 : ℕ∞ω) + 1 ≤ 2 by norm_num)).differentiable (by norm_num) z).clm_apply (differentiableAt_const h)
    have hfD := ((hf2.fderiv_right (show (1 : ℕ∞ω) + 1 ≤ 2 by norm_num)).differentiable (by norm_num) z).clm_apply (differentiableAt_const h)
    have hh : fderiv ℝ (fun p => fderiv ℝ E p h) z k = 0 := by
      rw [hdir, fderiv_fun_sub hgD hfD, sub_apply, hfdd, sub_self]
    rw [fderiv_clm_apply hD (differentiableAt_const h)] at hh
    simpa only [add_apply, ContinuousLinearMap.comp_apply,
      hEdz, zero_apply, zero_add, ContinuousLinearMap.flip_apply] using hh
  obtain ⟨D, hD⟩ := hfc.exists_bound_of_continuous hf.continuous
  have hEb (x) : ‖E x‖ ≤ C + D := (norm_sub_le _ _).trans (add_le_add (hC x) (hD x))
  -- Compact generator limits and the checked escape estimate squeeze the remainder.
  have hzero := remainder_limit n z P hP
    (fun q hq hqc => ⟨_, fun t => ((hgen z q hq hqc).1 t).1, (hgen z q hq hqc).2⟩) (by -- Apply the checked escape estimate.
      intro G hG hGb hGz
      obtain ⟨C₀, hC₀⟩ := hGb
      obtain ⟨r, hr, hGr⟩ := hGz
      obtain ⟨χ, hχ, _, hχb, hχs, _, hχlim⟩ :=
        toda_row_lift_localization_limit n z P ψ
          (fun q hq hqc => ⟨fun t => ((hgen z q hq hqc).1 t).1,
            (hgen z q hq hqc).2⟩) r hr
      have hfar := toda_row_lift_cutoff_error_limit n P hP z r χ G hχ.continuous hχb hχs
        hG C₀ (le_trans (norm_nonneg _) (hC₀ z)) hC₀ hGr hχlim
      exact ⟨fun t => (hfar.1 t).1, hfar.2⟩)
    E hE (C + D) hEb hEz hEdz hEdd
  -- Matching derivatives identify every diagonal, drift and mixed generator term.
  have hflim := (hgen z f hf hfc).2
  simp only [hfd, hfdd] at hflim
  have hsum := hzero.2.add hflim
  simp only [zero_add] at hsum
  apply hsum.congr'
  filter_upwards [] with t
  rw [show E = (fun x => g x - f x) from rfl, integral_sub (hgi _) ((hgen z f hf hfc).1 _).1, hfz]
  ring

end PathLaws.Polymer.OCY
