module

public import KPZInvariance.Mollified.Regularity.GaussianMoments
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import PathLaws.StochasticIntegral.Continuous

/-! Hilbert FTC identities and measurable C¹ versions for [BI-5.2]. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology

namespace KPZInvariance

/-- Bochner L² integration agrees almost surely with scalar interval
integration, including reversed endpoints; the isometry step of [BI-5.2]. -/
theorem integral_l2_coeFn_interval {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [SigmaFinite P] (F : ℝ → Lp ℝ 2 P) (H : ℝ × Ω → ℝ)
    (mH : Measurable H) (hrep : ∀ x, (F x : Ω → ℝ) =ᵐ[P] fun ω => H (x, ω))
    (a b : ℝ) (hi : IntervalIntegrable F volume a b) :
    ∀ᵐ ω ∂P, IntervalIntegrable (fun x => H (x, ω)) volume a b ∧
      (∫ x in a..b, F x) ω = ∫ x in a..b, H (x, ω) := by
  have h₁ := GaussianAnalysis.integral_l2_coeFn (volume.restrict (Ioc a b)) P F H hi.1
    mH.stronglyMeasurable hrep
  have h₂ := GaussianAnalysis.integral_l2_coeFn (volume.restrict (Ioc b a)) P F H hi.2
    mH.stronglyMeasurable hrep
  filter_upwards [h₁, h₂, Lp.coeFn_sub (∫ x in Ioc a b, F x) (∫ x in Ioc b a, F x)]
    with ω h₁ω h₂ω hsub
  refine ⟨⟨h₁ω.1, h₂ω.1⟩, ?_⟩
  change ((∫ x in Ioc a b, F x) - ∫ x in Ioc b a, F x) ω = _
  rw [hsub, Pi.sub_apply, h₁ω.2, h₂ω.2]
  rfl

/-- Two integral identities produce a measurable C¹ version by first
integrating the second derivative and then the continuous first derivative;
the fundamental-theorem construction in [BI-5.2]. -/
theorem exists_c1_version_of_integral_identities {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [SigmaFinite P] (F G H : ℝ × Ω → ℝ)
    (mF : Measurable F) (mG : Measurable G) (mH : Measurable H)
    (hlocal : ∀ᵐ ω ∂P, ∀ a b : ℝ, IntervalIntegrable (fun x => H (x, ω)) volume a b)
    (hFG : ∀ x : ℝ, ∀ᵐ ω ∂P, IntervalIntegrable (fun y => G (y, ω)) volume 0 x ∧
      F (x, ω) = F (0, ω) + ∫ y in 0..x, G (y, ω))
    (hGH : ∀ x : ℝ, ∀ᵐ ω ∂P, IntervalIntegrable (fun y => H (y, ω)) volume 0 x ∧
      G (x, ω) = G (0, ω) + ∫ y in 0..x, H (y, ω)) :
    ∃ Z D : Ω → C(ℝ, ℝ), Measurable Z ∧ Measurable D ∧ (∀ ω, ContDiff ℝ 1 (Z ω)) ∧
      (∀ ω x, HasDerivAt (Z ω : ℝ → ℝ) (D ω x) x) ∧
      (∀ᵐ ω ∂P, ∀ x : ℝ, D ω x = G (0, ω) + ∫ y in 0..x, H (y, ω)) ∧
      ∀ x : ℝ, ∀ᵐ ω ∂P, Z ω x = F (x, ω) ∧ D ω x = G (x, ω) := by
  have mD (x : ℝ) : Measurable (fun ω => G (0, ω) + ∫ y in 0..x, H (y, ω)) := by
    have m₁ : Measurable (fun ω => ∫ y in Ioc 0 x, H (y, ω)) :=
      mH.stronglyMeasurable.integral_prod_left'.measurable
    have m₂ : Measurable (fun ω => ∫ y in Ioc x 0, H (y, ω)) :=
      mH.stronglyMeasurable.integral_prod_left'.measurable
    exact (mG.comp (f := fun ω => (0, ω)) measurable_prodMk_left).add (m₁.sub m₂)
  have hcontinuous : ∀ᵐ ω ∂P, Continuous (fun x => G (0, ω) + ∫ y in 0..x, H (y, ω)) :=
    hlocal.mono fun ω hω => continuous_const.add (intervalIntegral.continuous_primitive hω 0)
  obtain ⟨D, mDmap, hD⟩ := PathLaws.exists_measurable_continuousMap_version mD hcontinuous
  have hDx (x : ℝ) : (fun ω => D ω x) =ᵐ[P] fun ω => G (x, ω) := by
    filter_upwards [hD, hGH x] with ω hω hx
    exact (hω x).trans hx.2.symm
  have mDJ : Measurable (fun q : ℝ × Ω => D q.2 q.1) :=
    continuous_eval.measurable.comp ((mDmap.comp measurable_snd).prodMk measurable_fst)
  have hsections : ∀ᵐ ω ∂P, ∀ᵐ x ∂volume, D ω x = G (x, ω) :=
    (Measure.ae_ae_comm (μ := (volume : Measure ℝ)) (ν := P)
      (p := fun x ω => D ω x = G (x, ω)) (measurableSet_eq_fun mDJ mG)).mp
      (Filter.Eventually.of_forall hDx)
  let Z : Ω → C(ℝ, ℝ) := fun ω =>
    ⟨fun x => F (0, ω) + ∫ y in 0..x, D ω y,
      continuous_const.add (intervalIntegral.continuous_primitive
        (fun a b => (D ω).continuous.intervalIntegrable a b) 0)⟩
  have hder (ω : Ω) (x : ℝ) : HasDerivAt (Z ω : ℝ → ℝ) (D ω x) x :=
    (intervalIntegral.integral_hasDerivAt_right ((D ω).continuous.intervalIntegrable 0 x)
      (D ω).continuous.aestronglyMeasurable.stronglyMeasurableAtFilter
      (D ω).continuous.continuousAt).const_add _
  refine ⟨Z, D, ?_, mDmap, ?_, hder, hD, ?_⟩
  · apply ContinuousMap.measurable_iff_eval.mpr
    intro x
    have m₁ : Measurable (fun ω => ∫ y in Ioc 0 x, D ω y) :=
      mDJ.stronglyMeasurable.integral_prod_left'.measurable
    have m₂ : Measurable (fun ω => ∫ y in Ioc x 0, D ω y) :=
      mDJ.stronglyMeasurable.integral_prod_left'.measurable
    exact (mF.comp (f := fun ω => (0, ω)) measurable_prodMk_left).add
      (m₁.sub m₂)
  · intro ω
    apply contDiff_one_iff_deriv.mpr
    refine ⟨fun x => (hder ω x).differentiableAt, ?_⟩
    have hd : deriv (Z ω : ℝ → ℝ) = (D ω : ℝ → ℝ) := funext fun x => (hder ω x).deriv
    rw [hd]
    exact (D ω).continuous
  · intro x
    filter_upwards [hFG x, hsections, hDx x] with ω hω hs hx
    refine ⟨?_, hx⟩
    · change F (0, ω) + (∫ y in 0..x, D ω y) = F (x, ω)
      rw [intervalIntegral.integral_congr_ae (hs.mono fun _ hy _ => hy)]
      exact hω.2.symm

/-- The Hilbert-space fundamental theorem transfers through a bounded
linear map to the scalar representatives; [BI-5.2]. -/
theorem l2_fundamental_theorem_representative {H Ω : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H] [MeasurableSpace Ω]
    (P : Measure Ω) [SigmaFinite P] (U : H →L[ℝ] Lp ℝ 2 P)
    (k k' : ℝ → H) (hk : ∀ x, HasDerivAt k (k' x) x) (hk' : Continuous k')
    (F G : ℝ × Ω → ℝ) (mG : Measurable G)
    (hF : ∀ x, (U (k x) : Ω → ℝ) =ᵐ[P] fun ω => F (x, ω))
    (hG : ∀ x, (U (k' x) : Ω → ℝ) =ᵐ[P] fun ω => G (x, ω)) (x : ℝ) :
    ∀ᵐ ω ∂P, IntervalIntegrable (fun y => G (y, ω)) volume 0 x ∧
      F (x, ω) = F (0, ω) + ∫ y in 0..x, G (y, ω) := by
  have hd (y : ℝ) : HasDerivAt (fun t => U (k t)) (U (k' y)) y :=
    U.hasFDerivAt.comp_hasDerivAt y (hk y)
  have hi : IntervalIntegrable (fun y => U (k' y)) volume 0 x :=
    (U.continuous.comp hk').intervalIntegrable 0 x
  have hI := integral_l2_coeFn_interval P (fun y => U (k' y)) G mG hG 0 x hi
  have he : (∫ y in 0..x, U (k' y)) = U (k x) - U (k 0) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hd y) hi
  filter_upwards [hI, hF x, hF 0, Lp.coeFn_sub (U (k x)) (U (k 0))] with ω hω hx h0 hs
  refine ⟨hω.1, ?_⟩
  have h := hω.2
  rw [he, hs, Pi.sub_apply, hx, h0] at h
  linarith only [h]

/-- Smooth compactly supported frozen-path tests depend continuously on
the uniform path, also for the second derivative kernel; [BI-5.2]. -/
theorem continuous_frozenPathTest (s : ℝ) (T : ℝ≥0) (f : ℝ → ℝ)
    (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) (hc : HasCompactSupport f) :
    Continuous (frozenPathTest s T f hf.continuous hc) := by
  have hb (X Y : C(Icc (0 : ℝ) (T : ℝ), ℝ)) := norm_sub_timeBand_test_le s T f hf hc X Y
    (frozenPathTest s T f hf.continuous hc X) (frozenPathTest s T f hf.continuous hc Y)
    (MemLp.coeFn_toLp _) (MemLp.coeFn_toLp _)
  let L : ℝ≥0 := ⟨Real.sqrt T * Real.sqrt (∫ z, deriv f z ^ 2), by positivity⟩
  apply LipschitzWith.continuous (K := L)
  apply LipschitzWith.of_dist_le_mul
  intro X Y
  rw [show (L : ℝ) = Real.sqrt T * Real.sqrt (∫ z, deriv f z ^ 2) from rfl, dist_eq_norm, dist_eq_norm]
  exact (hb X Y).2

/-- Uniformly bounded Gaussian test norms give every finite polynomial
moment on a finite parameter space, for any jointly measurable version;
the differentiated-kernel moment estimate in [BI-5.2]. -/
theorem gaussian_parameter_memLp {H A Ω : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [MeasurableSpace A] [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (W : H → Ω → ℝ)
    (hW : GaussianAnalysis.IsIsonormalProcess P W) (μ : Measure A) [IsFiniteMeasure μ]
    (F : A × Ω → ℝ) (mF : Measurable F) (k : A → H)
    (hrep : ∀ a, (fun ω => F (a, ω)) =ᵐ[P] W (k a))
    (R : ℝ) (hb : ∀ a, ‖k a‖ ^ 2 ≤ R) (q : ℝ) (hq : 0 < q) :
    MemLp F (ENNReal.ofReal q) (μ.prod P) := by
  have hi : Integrable (fun z => |F z| ^ q) (μ.prod P) := by
    apply (integrable_prod_iff (mF.norm.pow_const q).aestronglyMeasurable).2
    have hs (a : A) : Integrable (fun ω => |F (a, ω)| ^ q) P ∧
        (∫ ω, |F (a, ω)| ^ q ∂P) ≤ 2 * Real.exp (q ^ 2 * R) := by
      have h := isonormal_polynomial_exp_moment P W hW (k a) 0 q 0 hq.le
      simp only [zero_mul, Real.exp_zero, mul_one, norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0),
        mul_zero, add_zero] at h
      have heq : (fun ω => |F (a, ω)| ^ q) =ᵐ[P] fun ω => |W (k a) ω| ^ q :=
        (hrep a).mono fun ω hω => congrArg (fun x : ℝ => |x| ^ q) hω
      refine ⟨h.1.congr heq.symm, ?_⟩
      rw [integral_congr_ae heq]
      exact h.2.trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hb a) (sq_nonneg q))) zero_le_two)
    refine ⟨Filter.Eventually.of_forall fun a => (hs a).1, ?_⟩
    apply (integrable_const (2 * Real.exp (q ^ 2 * R))).mono'
      (mF.norm.pow_const q).aestronglyMeasurable.norm.integral_prod_right'
    filter_upwards with a
    change ‖∫ ω, ‖|F (a, ω)| ^ q‖ ∂P‖ ≤ 2 * Real.exp (q ^ 2 * R)
    simp_rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) q)]
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) q)]
    exact (hs a).2
  apply (integrable_norm_rpow_iff mF.aestronglyMeasurable
    (ne_of_gt (ENNReal.ofReal_pos.mpr hq)) ENNReal.ofReal_ne_top).mp
  simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hq.le] using hi

/-- Difference quotients make the derivatives of measurable smooth sections
jointly measurable; [BI-5.2]. -/
theorem measurable_deriv_sections {Ω : Type*} [MeasurableSpace Ω]
    (F : ℝ × Ω → ℝ) (mF : Measurable F)
    (hd : ∀ ω, Differentiable ℝ (fun x => F (x, ω))) :
    Measurable (fun q : ℝ × Ω => deriv (fun x => F (x, q.2)) q.1) := by
  let t := fun n : ℕ => 1 / ((n : ℝ) + 1)
  have ht : Filter.Tendsto t Filter.atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Filter.Eventually.of_forall fun n => by change 0 < 1 / ((n : ℝ) + 1); positivity⟩
  apply measurable_of_tendsto_metrizable (f := fun n q =>
    (t n)⁻¹ * (F (q.1 + t n, q.2) - F q))
  · intro n
    exact ((mF.comp (f := fun q => (q.1 + t n, q.2))
      ((measurable_fst.add_const _).prodMk measurable_snd)).sub mF).const_mul _
  · apply tendsto_pi_nhds.mpr
    intro q
    exact (hd q.2 q.1).hasDerivAt.tendsto_slope_zero_right.comp ht

/-- Translated reference segments are jointly continuous, including their
starting point; [BI-5.2]. -/
theorem continuous_brownianSegment_joint (T : ℝ≥0) :
    Continuous (fun q : ℝ × C(ℝ≥0, ℝ) => PathLaws.brownianSegment T q.1 q.2) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun q : (ℝ × C(ℝ≥0, ℝ)) × Icc (0 : ℝ) (T : ℝ) =>
    q.1.1 + q.1.2 ⟨q.2.1, q.2.2.1⟩)
  fun_prop

/-- The starting-point derivative of a general translated frozen-path test;
the reference-path parameterization in [BI-5.2]. -/
theorem hasDerivAt_reference_test (s : ℝ) (T : ℝ≥0) (f : ℝ → ℝ)
    (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) (hc : HasCompactSupport f)
    (w : C(ℝ≥0, ℝ)) (x : ℝ) :
    HasDerivAt (fun y => frozenPathTest s T f hf.continuous hc (PathLaws.brownianSegment T y w))
      (frozenPathTest s T (deriv f) (hf.continuous_deriv (by simp)) hc.deriv
        (PathLaws.brownianSegment T x w)) x := by
  have heq (y : ℝ) : PathLaws.brownianSegment T 0 w + ContinuousMap.const _ y =
      PathLaws.brownianSegment T y w := by
    ext u
    change (0 + w ⟨u.1, u.2.1⟩) + y = y + w ⟨u.1, u.2.1⟩
    ring
  simpa only [heq] using hasDerivAt_frozenPathTest_translate s T f hf hc
    (PathLaws.brownianSegment T 0 w) x

/-- Compact interval bounds for a scalar primitive, used to dominate the
path weight and its first derivative in [BI-5.2]. -/
theorem primitive_abs_bound {f g : ℝ → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (hi : IntegrableOn g (Icc (-r) r))
    (hrep : ∀ x ∈ Icc (-r) r, f x = f 0 + ∫ y in 0..x, g y)
    {x : ℝ} (hx : x ∈ Icc (-r) r) :
    |f x| ≤ |f 0| + ∫ y in Icc (-r) r, |g y| := by
  have hsubset : uIoc 0 x ⊆ Icc (-r) r := by
    intro y hy
    by_cases h : 0 ≤ x
    · rw [uIoc_of_le h] at hy
      exact ⟨(neg_nonpos.mpr hr).trans hy.1.le, hy.2.trans hx.2⟩
    · rw [uIoc_of_ge (le_of_not_ge h)] at hy
      exact ⟨hx.1.trans hy.1.le, hy.2.trans hr⟩
  have hnorm := intervalIntegral.norm_integral_le_integral_norm_uIoc
    (f := g) (a := 0) (b := x) (μ := (volume : Measure ℝ))
  have hset := setIntegral_mono_set hi.norm (Filter.Eventually.of_forall fun _ => norm_nonneg _)
    (Filter.Eventually.of_forall fun _ hy => hsubset hy)
  rw [hrep x hx]
  exact (abs_add_le _ _).trans (add_le_add le_rfl
    (by simpa only [Real.norm_eq_abs] using hnorm.trans hset))

/-- A countable compact exhaustion supplies local interval integrability;
the simultaneous spatial construction in [BI-5.2]. -/
theorem intervalIntegrable_of_exhaustion {f : ℝ → ℝ}
    (h : ∀ n : ℕ, IntegrableOn f (Icc (-(n : ℝ)) n)) (a b : ℝ) :
    IntervalIntegrable f volume a b := by
  obtain ⟨n, hn⟩ := exists_nat_gt (max |a| |b|)
  have ha := abs_le.mp ((le_max_left |a| |b|).trans hn.le)
  have hb := abs_le.mp ((le_max_right |a| |b|).trans hn.le)
  apply intervalIntegrable_iff.mpr
  apply (h n).mono_set
  intro x hx
  by_cases hab : a ≤ b
  · rw [uIoc_of_le hab] at hx
    exact ⟨ha.1.trans hx.1.le, hx.2.trans hb.2⟩
  · rw [uIoc_of_ge (le_of_not_ge hab)] at hx
    exact ⟨hb.1.trans hx.1.le, hx.2.trans ha.2⟩

/-- A twice differentiable Hilbert test family gives the two scalar
fundamental-theorem identities on a product parameter space; [BI-5.2]. -/
theorem hilbert_kernel_integral_identities {H A Ω : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H] [MeasurableSpace A] [MeasurableSpace Ω]
    (ρ : Measure A) [SigmaFinite ρ] (P : Measure Ω) [SigmaFinite P]
    (U : H →L[ℝ] Lp ℝ 2 P) (k₀ k₁ k₂ : ℝ × A → H)
    (hk₀ : ∀ a x, HasDerivAt (fun y => k₀ (y, a)) (k₁ (x, a)) x)
    (hk₁ : ∀ a x, HasDerivAt (fun y => k₁ (y, a)) (k₂ (x, a)) x)
    (hc₁ : ∀ a, Continuous (fun x => k₁ (x, a)))
    (hc₂ : ∀ a, Continuous (fun x => k₂ (x, a)))
    (Q₀ Q₁ Q₂ : ℝ × (A × Ω) → ℝ) (m₀ : Measurable Q₀) (m₁ : Measurable Q₁) (m₂ : Measurable Q₂)
    (hr₀ : ∀ x a, (U (k₀ (x, a)) : Ω → ℝ) =ᵐ[P] fun ω => Q₀ (x, (a, ω)))
    (hr₁ : ∀ x a, (U (k₁ (x, a)) : Ω → ℝ) =ᵐ[P] fun ω => Q₁ (x, (a, ω)))
    (hr₂ : ∀ x a, (U (k₂ (x, a)) : Ω → ℝ) =ᵐ[P] fun ω => Q₂ (x, (a, ω))) :
    (∀ x : ℝ, ∀ᵐ θ ∂ρ.prod P, IntervalIntegrable (fun y => Q₁ (y, θ)) volume 0 x ∧
      Q₀ (x, θ) = Q₀ (0, θ) + ∫ y in 0..x, Q₁ (y, θ)) ∧
    (∀ x : ℝ, ∀ᵐ θ ∂ρ.prod P, IntervalIntegrable (fun y => Q₂ (y, θ)) volume 0 x ∧
      Q₁ (x, θ) = Q₁ (0, θ) + ∫ y in 0..x, Q₂ (y, θ)) := by
  have hstep (k k' : ℝ × A → H) (hd : ∀ a x, HasDerivAt (fun y => k (y, a)) (k' (x, a)) x)
      (hc : ∀ a, Continuous (fun x => k' (x, a)))
      (F G : ℝ × (A × Ω) → ℝ) (mF : Measurable F) (mG : Measurable G)
      (hF : ∀ x a, (U (k (x, a)) : Ω → ℝ) =ᵐ[P] fun ω => F (x, (a, ω)))
      (hG : ∀ x a, (U (k' (x, a)) : Ω → ℝ) =ᵐ[P] fun ω => G (x, (a, ω))) (x : ℝ) :
      ∀ᵐ θ ∂ρ.prod P, IntervalIntegrable (fun y => G (y, θ)) volume 0 x ∧
        F (x, θ) = F (0, θ) + ∫ y in 0..x, G (y, θ) := by
    have ml : Measurable (fun θ : A × Ω => F (x, θ)) :=
      mF.comp (f := fun θ => (x, θ)) measurable_prodMk_left
    have m₁ : Measurable (fun θ : A × Ω => ∫ y in Ioc 0 x, G (y, θ)) :=
      mG.stronglyMeasurable.integral_prod_left'.measurable
    have m₂ : Measurable (fun θ : A × Ω => ∫ y in Ioc x 0, G (y, θ)) :=
      mG.stronglyMeasurable.integral_prod_left'.measurable
    have mr : Measurable (fun θ : A × Ω => F (0, θ) + ∫ y in 0..x, G (y, θ)) :=
      (mF.comp (f := fun θ => (0, θ)) measurable_prodMk_left).add (m₁.sub m₂)
    have mInt : MeasurableSet {θ : A × Ω | IntervalIntegrable (fun y => G (y, θ)) volume 0 x} := by
      have mSwap : StronglyMeasurable (fun q : (A × Ω) × ℝ => G (q.2, q.1)) :=
        (mG.comp measurable_swap).stronglyMeasurable
      exact (measurableSet_integrable (μ := volume.restrict (Ioc 0 x)) mSwap).inter
        (measurableSet_integrable (μ := volume.restrict (Ioc x 0)) mSwap)
    apply (Measure.ae_prod_iff_ae_ae (mInt.inter (measurableSet_eq_fun ml mr))).mpr
    apply Filter.Eventually.of_forall
    intro a
    have mg : Measurable (fun q : ℝ × Ω => G (q.1, (a, q.2))) :=
      mG.comp (f := fun q : ℝ × Ω => (q.1, (a, q.2)))
        (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
    exact l2_fundamental_theorem_representative P U (fun y => k (y, a)) (fun y => k' (y, a))
      (hd a) (hc a) (fun q => F (q.1, (a, q.2))) _ mg
      (fun y => hF y a) (fun y => hG y a) x
  exact ⟨hstep k₀ k₁ hk₀ hc₁ Q₀ Q₁ m₀ m₁ hr₀ hr₁,
    hstep k₁ k₂ hk₁ hc₂ Q₁ Q₂ m₁ m₂ hr₁ hr₂⟩

/-- Gaussian bounds on a finite spatial interval commute with the common
reference-path parameterization; the compact moment step of [BI-5.2]. -/
theorem gaussian_spatial_memLp {H A Ω : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [MeasurableSpace A] [MeasurableSpace Ω]
    (ρ : Measure A) [IsProbabilityMeasure ρ] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : H → Ω → ℝ) (hW : GaussianAnalysis.IsIsonormalProcess P W)
    (F : ℝ × (A × Ω) → ℝ) (mF : Measurable F) (k : ℝ × A → H)
    (hr : ∀ x a, (fun ω => F (x, (a, ω))) =ᵐ[P] W (k (x, a)))
    (R : ℝ) (hb : ∀ x a, ‖k (x, a)‖ ^ 2 ≤ R)
    (q : ℝ) (hq : 0 < q) (r : ℝ) :
    MemLp F (ENNReal.ofReal q) ((volume.restrict (Icc (-r) r)).prod (ρ.prod P)) := by
  let μ := (volume : Measure ℝ).restrict (Icc (-r) r)
  have : IsFiniteMeasure μ := ⟨by simp only [μ, Measure.restrict_apply_univ]; exact isCompact_Icc.measure_lt_top⟩
  have mf : Measurable (fun z : (ℝ × A) × Ω => F (z.1.1, (z.1.2, z.2))) :=
    mF.comp (f := fun z : (ℝ × A) × Ω => (z.1.1, (z.1.2, z.2)))
      (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
  have hm := gaussian_parameter_memLp P W hW (μ.prod ρ) _ mf k
    (fun z => hr z.1 z.2) R (fun z => hb z.1 z.2) q hq
  have hmap := measurePreserving_prodAssoc μ ρ P
  apply (memLp_map_measure_iff (g := F) (by rw [hmap.map_eq]; exact mF.aestronglyMeasurable)
    hmap.measurable.aemeasurable).mpr at hm
  rw [hmap.map_eq] at hm
  exact hm

/-- The Gaussian kernel construction of the C¹ logarithmic weight:
two Hilbert fundamental-theorem identities and compact Gaussian moments;
[BI-5.2]. -/
theorem isonormal_kernel_c1_version {H A Ω : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [MeasurableSpace A] [MeasurableSpace Ω]
    (ρ : Measure A) [IsProbabilityMeasure ρ] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : H → Ω → ℝ) (hW : GaussianAnalysis.IsIsonormalProcess P W)
    (k₀ k₁ k₂ : ℝ × A → H)
    (hk₀ : ∀ a x, HasDerivAt (fun y => k₀ (y, a)) (k₁ (x, a)) x)
    (hk₁ : ∀ a x, HasDerivAt (fun y => k₁ (y, a)) (k₂ (x, a)) x)
    (hc₁ : ∀ a, Continuous (fun x => k₁ (x, a)))
    (hc₂ : ∀ a, Continuous (fun x => k₂ (x, a)))
    (Q₀ Q₁ Q₂ : ℝ × (A × Ω) → ℝ) (m₀ : Measurable Q₀) (m₁ : Measurable Q₁) (m₂ : Measurable Q₂)
    (hr₀ : ∀ x a, (fun ω => Q₀ (x, (a, ω))) =ᵐ[P] W (k₀ (x, a)))
    (hr₁ : ∀ x a, (fun ω => Q₁ (x, (a, ω))) =ᵐ[P] W (k₁ (x, a)))
    (hr₂ : ∀ x a, (fun ω => Q₂ (x, (a, ω))) =ᵐ[P] W (k₂ (x, a)))
    (R : ℝ) (hb : ∀ x a, ‖k₂ (x, a)‖ ^ 2 ≤ R) :
    ∃ Z D : A × Ω → C(ℝ, ℝ), Measurable Z ∧ Measurable D ∧
      (∀ θ, ContDiff ℝ 1 (Z θ)) ∧ (∀ θ x, HasDerivAt (Z θ : ℝ → ℝ) (D θ x) x) ∧
      (∀ᵐ θ ∂ρ.prod P, ∀ a b, IntervalIntegrable (fun x => Q₂ (x, θ)) volume a b) ∧
      (∀ᵐ θ ∂ρ.prod P, ∀ x, D θ x = Q₁ (0, θ) + ∫ y in 0..x, Q₂ (y, θ)) ∧
      ∀ x, ∀ᵐ θ ∂ρ.prod P, Z θ x = Q₀ (x, θ) ∧ D θ x = Q₁ (x, θ) := by
  obtain ⟨U, hU, _⟩ := hW.exists_linearIsometry_provider P W
  have hi (n : ℕ) : ∀ᵐ θ ∂ρ.prod P,
      IntegrableOn (fun x => Q₂ (x, θ)) (Icc (-(n : ℝ)) n) := by
    have hh := gaussian_spatial_memLp ρ P W hW Q₂ m₂ k₂ hr₂ R hb 2 (by norm_num) n
    have hh' : Integrable Q₂ ((volume.restrict (Icc (-(n : ℝ)) n)).prod (ρ.prod P)) := by
      have : IsFiniteMeasure ((volume : Measure ℝ).restrict (Icc (-(n : ℝ)) n)) :=
        ⟨by simpa only [Measure.restrict_apply_univ] using (isCompact_Icc (a := -(n : ℝ)) (b := n)).measure_lt_top⟩
      exact hh.integrable (by norm_num)
    exact hh'.prod_left_ae
  have hlocal : ∀ᵐ θ ∂ρ.prod P, ∀ a b : ℝ,
      IntervalIntegrable (fun x => Q₂ (x, θ)) volume a b :=
    (ae_all_iff.mpr hi).mono fun θ hθ => intervalIntegrable_of_exhaustion hθ
  have hids := hilbert_kernel_integral_identities ρ P U.toContinuousLinearMap
    k₀ k₁ k₂ hk₀ hk₁ hc₁ hc₂ Q₀ Q₁ Q₂ m₀ m₁ m₂
    (fun x a => (hU _).trans (hr₀ x a).symm)
    (fun x a => (hU _).trans (hr₁ x a).symm)
    (fun x a => (hU _).trans (hr₂ x a).symm)
  obtain ⟨Z, D, mZ, mD, hZ, hd, hp, hr⟩ :=
    exists_c1_version_of_integral_identities (ρ.prod P) Q₀ Q₁ Q₂ m₀ m₁ m₂ hlocal hids.1 hids.2
  exact ⟨Z, D, mZ, mD, hZ, hd, hlocal, hp, hr⟩

end KPZInvariance
