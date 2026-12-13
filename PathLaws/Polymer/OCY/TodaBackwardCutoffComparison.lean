module

public import PathLaws.Polymer.OCY.TodaRowLinkMovingTests
public import PathLaws.Polymer.OCY.TodaSmoothTestDetermination

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ContDiff NNReal

namespace PathLaws.Polymer.OCY

private theorem directional_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f g : E → ℝ) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (x v : E) :
    fderiv ℝ (fun z => f z * g z) x v =
      f x * fderiv ℝ g x v + g x * fderiv ℝ f x v := by
  -- Apply the first-order product rule in the prescribed direction.
  rw [fderiv_fun_mul (hf.differentiable (by simp) x) (hg.differentiable (by simp) x)]
  rfl

/-- The mixed directional product rule used by the generator in
`exists_toda_row_link_two_moving_forward_identities`. -/
theorem toda_directional_second_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f g : E → ℝ) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (x v w : E) :
    fderiv ℝ (fun z => fderiv ℝ (fun p => f p * g p) z v) x w =
      f x * fderiv ℝ (fun z => fderiv ℝ g z v) x w +
      g x * fderiv ℝ (fun z => fderiv ℝ f z v) x w +
      fderiv ℝ f x w * fderiv ℝ g x v +
      fderiv ℝ g x w * fderiv ℝ f x v := by
  -- Differentiate the first product rule in the second direction.
  have hdf : ContDiff ℝ ∞ (fun z => fderiv ℝ f z v) :=
    (hf.fderiv_right (by simp)).clm_apply contDiff_const
  have hdg : ContDiff ℝ ∞ (fun z => fderiv ℝ g z v) :=
    (hg.fderiv_right (by simp)).clm_apply contDiff_const
  simp_rw [directional_mul f g hf hg]
  rw [fderiv_fun_add (f := fun z => f z * fderiv ℝ g z v)
    (g := fun z => g z * fderiv ℝ f z v) ((hf.differentiable (by simp) x).mul (hdg.differentiable (by simp) x))
    ((hg.differentiable (by simp) x).mul (hdf.differentiable (by simp) x)),
    fderiv_fun_mul (hf.differentiable (by simp) x) (hdg.differentiable (by simp) x),
    fderiv_fun_mul (hg.differentiable (by simp) x) (hdf.differentiable (by simp) x)]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

private theorem sum_second_mul {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype ι] (f g : E → ℝ) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (x : E) (v w : ι → E) :
    (∑ i, fderiv ℝ (fun z => fderiv ℝ (fun p => f p * g p) z (v i)) x (w i)) =
    f x * (∑ i, fderiv ℝ (fun z => fderiv ℝ g z (v i)) x (w i)) +
    g x * (∑ i, fderiv ℝ (fun z => fderiv ℝ f z (v i)) x (w i)) +
    (∑ i, fderiv ℝ f x (w i) * fderiv ℝ g x (v i)) +
    ∑ i, fderiv ℝ g x (w i) * fderiv ℝ f x (v i) := by
  classical
  -- Expand each summand in its two specified directions.
  calc
    _ = ∑ i, (f x * fderiv ℝ (fun z => fderiv ℝ g z (v i)) x (w i) +
      g x * fderiv ℝ (fun z => fderiv ℝ f z (v i)) x (w i) +
      fderiv ℝ f x (w i) * fderiv ℝ g x (v i) +
      fderiv ℝ g x (w i) * fderiv ℝ f x (v i)) := by
        apply Finset.sum_congr rfl
        intro i _
        exact toda_directional_second_mul f g hf hg x (v i) (w i)
    _ = _ := by simp only [Finset.sum_add_distrib, Finset.mul_sum]

private theorem sum_first_mul {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype ι] (f g : E → ℝ) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (x : E) (v : ι → E) (a : ι → ℝ) :
    (∑ i, a i * fderiv ℝ (fun p => f p * g p) x (v i)) =
      f x * (∑ i, a i * fderiv ℝ g x (v i)) +
      g x * (∑ i, a i * fderiv ℝ f x (v i)) := by
  classical
  -- Expand the first derivative in each drift summand and factor the values.
  calc
    _ = ∑ i, (f x * (a i * fderiv ℝ g x (v i)) +
      g x * (a i * fderiv ℝ f x (v i))) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [directional_mul f g hf hg]
        ring
    _ = _ := by simp only [Finset.sum_add_distrib, Finset.mul_sum]

/-- The mixed generator in `exists_toda_row_link_two_moving_forward_identities`
satisfies the product rule with both mixed directional products. -/
theorem toda_row_link_generator_product (n : ℕ) (ψ : TodaState n → ℝ)
    (f g : TodaState (n + 1) × TodaState n → ℝ)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (z : TodaState (n + 1) × TodaState n) :
    let U := TodaState (n + 1)
    let V := TodaState n
    let X := fun j : Fin (n + 2) => ((Pi.single j 1 : U), (0 : V))
    let Y := fun i : Fin (n + 1) => ((0 : U), (Pi.single i 1 : V))
    let b := fun (p : U × V) (i : Fin (n + 1)) => Real.exp (p.1 i.succ - p.2 i)
    let d : U × V → U := fun p => (Fin.snoc (b p) 0 : U) - Fin.cons 0 (b p)
    let γ := fun (y : V) (i : Fin (n + 1)) => fderiv ℝ ψ y (Pi.single i 1) / ψ y
    let G := fun (h : U × V → ℝ) (p : U × V) =>
      (1 / 2 : ℝ) * ((∑ j, fderiv ℝ (fun q => fderiv ℝ h q (X j)) p (X j)) +
        ∑ i, fderiv ℝ (fun q => fderiv ℝ h q (Y i)) p (Y i)) +
      (∑ i, fderiv ℝ (fun q => fderiv ℝ h q (X i.castSucc)) p (Y i)) +
      (∑ j, d p j * fderiv ℝ h p (X j)) +
      ∑ i, γ p.2 i * (fderiv ℝ h p (Y i) + fderiv ℝ h p (X i.castSucc))
    G (fun p => f p * g p) z = f z * G g z + g z * G f z +
      (∑ j, fderiv ℝ f z (X j) * fderiv ℝ g z (X j)) +
      (∑ i, fderiv ℝ f z (Y i) * fderiv ℝ g z (Y i)) +
      ∑ i, (fderiv ℝ f z (X i.castSucc) * fderiv ℝ g z (Y i) +
        fderiv ℝ f z (Y i) * fderiv ℝ g z (X i.castSucc)) := by
  classical
  intro U V X Y b d γ G
  -- Use separate sum identities for the diagonal, mixed, and drift terms.
  have hx := sum_second_mul f g hf hg z X X
  have hy := sum_second_mul f g hf hg z Y Y
  have hm := sum_second_mul f g hf hg z (fun i => X i.castSucc) Y
  have hd := sum_first_mul f g hf hg z X (d z)
  have hdy := sum_first_mul f g hf hg z Y (γ z.2)
  have hdx := sum_first_mul f g hf hg z (fun i => X i.castSucc) (γ z.2)
  dsimp only [G]
  simp only [mul_add, Finset.sum_add_distrib]
  rw [hx, hy, hm, hd, hdy, hdx]
  -- The two equal diagonal cross sums cancel the factor one half.
  simp only [mul_comm (fderiv ℝ g z _)]
  ring

/-- The time derivative of a spatially cut off test is the cutoff times the
moving-test derivative in `toda_moving_test_time_derivative`. -/
theorem toda_cutoff_time_derivative {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (χ : E → ℝ) (u : ℝ × E → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hu : ContDiff ℝ ∞ u) (t : ℝ) (z : E) :
    fderiv ℝ (fun p : ℝ × E => χ p.2 * u p) (t, z) (1, 0) =
      χ z * fderiv ℝ u (t, z) (1, 0) := by
  -- The spatial cutoff has zero derivative in the time direction.
  have hc : ContDiff ℝ ∞ (fun p : ℝ × E => χ p.2) := hχ.comp contDiff_snd
  rw [directional_mul _ u hc hu]
  have hz : fderiv ℝ (fun p : ℝ × E => χ p.2) (t, z) (1, 0) = 0 := by
    have hd := ((hχ.differentiable (by simp) z).hasFDerivAt.comp (t, z)
      (ContinuousLinearMap.snd ℝ ℝ E).hasFDerivAt).fderiv
    change fderiv ℝ (fun p : ℝ × E => χ p.2) (t, z) = _ at hd
    rw [hd]
    change fderiv ℝ χ z 0 = 0
    exact map_zero _
  simp only [hz, mul_zero, add_zero]

/-- The cutoff residual for the literal generator in
`exists_toda_row_link_two_moving_forward_identities`. -/
theorem toda_cutoff_moving_residual (n : ℕ) (ψ : TodaState n → ℝ)
    (χ : TodaState (n + 1) × TodaState n → ℝ)
    (u : ℝ × (TodaState (n + 1) × TodaState n) → ℝ)
    (hχ : ContDiff ℝ ∞ χ) (hu : ContDiff ℝ ∞ u)
    (t : ℝ) (z : TodaState (n + 1) × TodaState n) :
    let U := TodaState (n + 1)
    let V := TodaState n
    let X := fun j : Fin (n + 2) => ((Pi.single j 1 : U), (0 : V))
    let Y := fun i : Fin (n + 1) => ((0 : U), (Pi.single i 1 : V))
    let b := fun (p : U × V) (i : Fin (n + 1)) => Real.exp (p.1 i.succ - p.2 i)
    let d : U × V → U := fun p => (Fin.snoc (b p) 0 : U) - Fin.cons 0 (b p)
    let γ := fun (y : V) (i : Fin (n + 1)) => fderiv ℝ ψ y (Pi.single i 1) / ψ y
    let G := fun (h : U × V → ℝ) (p : U × V) =>
      (1 / 2 : ℝ) * ((∑ j, fderiv ℝ (fun q => fderiv ℝ h q (X j)) p (X j)) +
        ∑ i, fderiv ℝ (fun q => fderiv ℝ h q (Y i)) p (Y i)) +
      (∑ i, fderiv ℝ (fun q => fderiv ℝ h q (X i.castSucc)) p (Y i)) +
      (∑ j, d p j * fderiv ℝ h p (X j)) +
      ∑ i, γ p.2 i * (fderiv ℝ h p (Y i) + fderiv ℝ h p (X i.castSucc))
    fderiv ℝ (fun p : ℝ × (U × V) => χ p.2 * u p) (t, z) (1, 0) +
      G (fun p => χ p * u (t, p)) z =
      χ z * (fderiv ℝ u (t, z) (1, 0) + G (fun p => u (t, p)) z) +
      u (t, z) * G χ z +
      (∑ j, fderiv ℝ χ z (X j) * fderiv ℝ (fun p => u (t, p)) z (X j)) +
      (∑ i, fderiv ℝ χ z (Y i) * fderiv ℝ (fun p => u (t, p)) z (Y i)) +
      ∑ i, (fderiv ℝ χ z (X i.castSucc) * fderiv ℝ (fun p => u (t, p)) z (Y i) +
        fderiv ℝ χ z (Y i) * fderiv ℝ (fun p => u (t, p)) z (X i.castSucc)) := by
  intro U V X Y b d γ G
  -- Restrict the smooth moving test and apply the spatial product rule.
  have hs : ContDiff ℝ ∞ (fun p => u (t, p)) :=
    hu.comp (contDiff_const.prodMk contDiff_id)
  have hp := toda_row_link_generator_product n ψ χ (fun p => u (t, p)) hχ hs z
  change G (fun p => χ p * u (t, p)) z = _ at hp
  rw [toda_cutoff_time_derivative χ u hχ hu t z, hp]
  ring

/-- The two endpoint values in `exists_toda_row_link_two_moving_forward_identities`
are bounded by the time integrals of the absolute mean residuals. -/
theorem toda_forward_endpoint_abs_bound (T : ℝ≥0) (a₀ a₁ a₂ : ℝ)
    (r₁ r₂ : ℝ → ℝ)
    (hi₁ : IntervalIntegrable r₁ volume 0 T)
    (hi₂ : IntervalIntegrable r₂ volume 0 T)
    (h₁ : a₁ - a₀ = ∫ t in (0 : ℝ)..T, r₁ t)
    (h₂ : a₂ - a₀ = ∫ t in (0 : ℝ)..T, r₂ t) :
    IntervalIntegrable (fun t => |r₁ t|) volume 0 T ∧
    IntervalIntegrable (fun t => |r₂ t|) volume 0 T ∧
    |a₁ - a₂| ≤ (∫ t in (0 : ℝ)..T, |r₁ t|) +
      ∫ t in (0 : ℝ)..T, |r₂ t| := by
  refine ⟨hi₁.abs, hi₂.abs, ?_⟩
  -- Subtract the two forward identities and apply the triangle inequality.
  have heq : a₁ - a₂ = (∫ t in (0 : ℝ)..T, r₁ t) -
      ∫ t in (0 : ℝ)..T, r₂ t := by linarith only [h₁, h₂]
  rw [heq]
  calc
    _ ≤ |∫ t in (0 : ℝ)..T, r₁ t| + |∫ t in (0 : ℝ)..T, r₂ t| := abs_sub _ _
    _ ≤ _ := add_le_add (intervalIntegral.abs_integral_le_integral_abs T.2)
      (intervalIntegral.abs_integral_le_integral_abs T.2)

/-- The endpoint estimate in `toda_forward_endpoint_abs_bound` with the
absolute residual inside each spatial integral. -/
theorem toda_forward_endpoint_pointwise_abs_bound {E : Type*} [MeasurableSpace E]
    (T : ℝ≥0) (μ ν : ℝ≥0 → Measure E) (a₀ a₁ a₂ : ℝ)
    (r : ℝ → E → ℝ)
    (hsμ : ∀ t ∈ Icc (0 : ℝ) T, Integrable (r t) (μ t.toNNReal))
    (hsν : ∀ t ∈ Icc (0 : ℝ) T, Integrable (r t) (ν t.toNNReal))
    (htμ : IntervalIntegrable (fun t => ∫ z, r t z ∂μ t.toNNReal) volume 0 T)
    (htν : IntervalIntegrable (fun t => ∫ z, r t z ∂ν t.toNNReal) volume 0 T)
    (haμ : IntervalIntegrable (fun t => ∫ z, |r t z| ∂μ t.toNNReal) volume 0 T)
    (haν : IntervalIntegrable (fun t => ∫ z, |r t z| ∂ν t.toNNReal) volume 0 T)
    (hμ : a₁ - a₀ = ∫ t in (0 : ℝ)..T, ∫ z, r t z ∂μ t.toNNReal)
    (hν : a₂ - a₀ = ∫ t in (0 : ℝ)..T, ∫ z, r t z ∂ν t.toNNReal) :
    (∀ t ∈ Icc (0 : ℝ) T, Integrable (fun z => |r t z|) (μ t.toNNReal) ∧
      Integrable (fun z => |r t z|) (ν t.toNNReal)) ∧
    |a₁ - a₂| ≤ (∫ t in (0 : ℝ)..T, ∫ z, |r t z| ∂μ t.toNNReal) +
      ∫ t in (0 : ℝ)..T, ∫ z, |r t z| ∂ν t.toNNReal := by
  -- Spatial integrability passes to absolute values for both laws.
  refine ⟨fun t ht => ⟨(hsμ t ht).abs, (hsν t ht).abs⟩, ?_⟩
  -- The forward equations bound the endpoints by absolute mean residuals.
  have h := (toda_forward_endpoint_abs_bound T a₀ a₁ a₂
    (fun t => ∫ z, r t z ∂μ t.toNNReal)
    (fun t => ∫ z, r t z ∂ν t.toNNReal) htμ htν hμ hν).2.2
  apply h.trans
  -- The norm integral inequality holds pointwise and integrates in time.
  apply add_le_add
  · exact intervalIntegral.integral_mono_on T.property htμ.abs haμ
      (fun _ _ => MeasureTheory.abs_integral_le_integral_abs)
  · exact intervalIntegral.integral_mono_on T.property htν.abs haν
      (fun _ _ => MeasureTheory.abs_integral_le_integral_abs)

/-- Smooth approximation of the absolute residual in
`toda_forward_endpoint_pointwise_abs_bound`, with a uniform error. -/
theorem toda_smooth_abs_approximation {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r : E → ℝ) (hr : ContDiff ℝ ∞ r) (δ : ℝ) (hδ : 0 < δ) :
    ContDiff ℝ ∞ (fun z => Real.sqrt (r z ^ 2 + δ ^ 2) - δ) ∧
    (∀ z, r z = 0 → Real.sqrt (r z ^ 2 + δ ^ 2) - δ = 0) ∧
    ∀ z, abs ((Real.sqrt (r z ^ 2 + δ ^ 2) - δ) - |r z|) ≤ δ := by
  -- The positive square under the root makes the regularization smooth.
  have hp (z : E) : 0 < r z ^ 2 + δ ^ 2 := by positivity
  refine ⟨((hr.pow 2).add contDiff_const).sqrt (fun z => (hp z).ne') |>.sub contDiff_const,
    ?_, ?_⟩
  · intro z hz
    rw [hz]
    norm_num [Real.sqrt_sq hδ.le]
  · intro z
    -- Compare squares to trap the regularization between |r| - δ and |r|.
    have hs : 0 ≤ Real.sqrt (r z ^ 2 + δ ^ 2) := Real.sqrt_nonneg _
    have he : (Real.sqrt (r z ^ 2 + δ ^ 2)) ^ 2 = r z ^ 2 + δ ^ 2 :=
      Real.sq_sqrt (hp z).le
    have ha : 0 ≤ |r z| := abs_nonneg _
    have hasq : |r z| ^ 2 = r z ^ 2 := sq_abs _
    apply abs_le.mpr
    constructor <;> nlinarith [sq_nonneg (Real.sqrt (r z ^ 2 + δ ^ 2) - |r z|),
      sq_nonneg (Real.sqrt (r z ^ 2 + δ ^ 2) - |r z| - δ)]

/-- A scalar function is continuous when it agrees with an interval-integral
primitive on the horizon. The identity is the moving-test forward equation
from `exists_toda_row_link_two_moving_forward_identities`. -/
theorem toda_moving_forward_primitive_continuous (T : ℝ≥0) (a R : ℝ → ℝ)
    (hi : IntervalIntegrable R volume 0 T)
    (hforward : ∀ t ∈ Icc (0 : ℝ) T,
      a t - a 0 = ∫ s in (0 : ℝ)..t, R s) :
    ContinuousOn a (Icc 0 T) := by
  let A : ℝ → ℝ := fun t => a 0 + ∫ s in (0 : ℝ)..t, R s
  -- The primitive is continuous on the horizon, including the zero-length case.
  have hac : AbsolutelyContinuousOnInterval A 0 (T : ℝ) :=
    (contDiff_const.contDiffOn.absolutelyContinuousOnInterval).add
      (hi.absolutelyContinuousOnInterval_intervalIntegral (by simp))
  have hc : ContinuousOn A (Icc 0 (T : ℝ)) := by
    simpa only [uIcc_of_le (show (0 : ℝ) ≤ T from T.property)] using hac.continuousOn
  -- The forward identity identifies this primitive with the scalar function.
  apply hc.congr
  intro t ht
  dsimp only [A]
  linarith only [hforward t ht]

/-- Probability integration preserves the uniform approximation in
`toda_smooth_abs_approximation`. -/
theorem toda_smooth_abs_expectation_bound {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] (μ : Measure E) [IsProbabilityMeasure μ]
    (r : E → ℝ) (hr : ContDiff ℝ ∞ r) (δ : ℝ) (hδ : 0 < δ)
    (hi : Integrable r μ)
    (hj : Integrable (fun z => Real.sqrt (r z ^ 2 + δ ^ 2) - δ) μ) :
    Integrable (fun z => |r z|) μ ∧
    abs ((∫ z, Real.sqrt (r z ^ 2 + δ ^ 2) - δ ∂μ) - ∫ z, |r z| ∂μ) ≤ δ := by
  -- Both functions are integrable, and the probability law preserves the uniform bound.
  refine ⟨hi.abs, ?_⟩
  rw [← integral_sub hj hi.abs]
  have h := norm_integral_le_of_norm_le_const (μ := μ)
    (f := fun z => Real.sqrt (r z ^ 2 + δ ^ 2) - δ - |r z|) (C := δ)
    (Filter.Eventually.of_forall (fun z => by
      simpa only [Real.norm_eq_abs] using (toda_smooth_abs_approximation r hr δ hδ).2.2 z))
  simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using h

/-- Uniform smoothing and continuity of the regularized expectations imply
integrability of the absolute residual in `toda_forward_endpoint_pointwise_abs_bound`. -/
theorem toda_absolute_residual_time_integrable {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : ℝ≥0 → Measure E) (hp : ∀ t, IsProbabilityMeasure (μ t))
    (T : ℝ≥0) (r : ℝ × E → ℝ) (hr : ContDiff ℝ ∞ r)
    (K : Set E) (hK : IsCompact K) (hz : ∀ t z, z ∉ K → r (t,z) = 0)
    (hc : ∀ δ > 0, ContinuousOn (fun t : ℝ =>
      ∫ z, Real.sqrt (r (t,z) ^ 2 + δ ^ 2) - δ ∂μ t.toNNReal) (Icc 0 T)) :
    (∀ t, Integrable (fun z => |r (t,z)|) (μ t.toNNReal)) ∧
    IntervalIntegrable (fun t : ℝ => ∫ z, |r (t,z)| ∂μ t.toNNReal) volume 0 T := by
  -- Every residual slice and its smooth approximation have the same compact support.
  have hs (t : ℝ) : ContDiff ℝ ∞ (fun z => r (t,z)) :=
    hr.comp (contDiff_const.prodMk contDiff_id)
  have hi (t : ℝ) : Integrable (fun z => r (t,z)) (μ t.toNNReal) := by
    let := hp t.toNNReal
    exact (hs t).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.intro hK (hz t))
  have hj (t δ : ℝ) (hδ : 0 < δ) :
      Integrable (fun z => Real.sqrt (r (t,z) ^ 2 + δ ^ 2) - δ) (μ t.toNNReal) := by
    let := hp t.toNNReal
    have ha := toda_smooth_abs_approximation (fun z => r (t,z)) (hs t) δ hδ
    exact ha.1.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.intro hK (fun z hzk => ha.2.1 z (hz t z hzk)))
  refine ⟨fun t => (hi t).abs, ?_⟩
  -- The regularized expectations uniformly approximate the absolute expectation.
  have hb (δ : ℝ) (hδ : 0 < δ) (t : ℝ) :
      dist (∫ z, |r (t,z)| ∂μ t.toNNReal)
        (∫ z, Real.sqrt (r (t,z) ^ 2 + δ ^ 2) - δ ∂μ t.toNNReal) ≤ δ := by
    let := hp t.toNNReal
    simpa only [Real.dist_eq, abs_sub_comm] using
      (toda_smooth_abs_expectation_bound (μ t.toNNReal) (fun z => r (t,z))
        (hs t) δ hδ (hi t) (hj t δ hδ)).2
  have hcontinuous : ContinuousOn (fun t : ℝ => ∫ z, |r (t,z)| ∂μ t.toNNReal)
      (Icc 0 T) := by
    apply Metric.continuousOn_iff.mpr
    intro t ht ε hε
    obtain ⟨η, hη, hηbound⟩ := Metric.continuousOn_iff.mp (hc (ε / 3) (by positivity))
      t ht (ε / 3) (by positivity)
    refine ⟨η, hη, fun s hs hst => ?_⟩
    have htri := dist_triangle (∫ z, |r (s,z)| ∂μ s.toNNReal)
      (∫ z, Real.sqrt (r (s,z) ^ 2 + (ε / 3) ^ 2) - ε / 3 ∂μ s.toNNReal)
      (∫ z, |r (t,z)| ∂μ t.toNNReal)
    have htri' := dist_triangle
      (∫ z, Real.sqrt (r (s,z) ^ 2 + (ε / 3) ^ 2) - ε / 3 ∂μ s.toNNReal)
      (∫ z, Real.sqrt (r (t,z) ^ 2 + (ε / 3) ^ 2) - ε / 3 ∂μ t.toNNReal)
      (∫ z, |r (t,z)| ∂μ t.toNNReal)
    have h1 := hb (ε / 3) (by positivity) s
    have h2 := hb (ε / 3) (by positivity) t
    have h3 := hηbound s hs hst
    rw [dist_comm] at h2
    linarith only [htri, htri', h1, h2, h3]
  -- Continuity on the finite horizon supplies interval integrability.
  exact hcontinuous.intervalIntegrable_of_Icc T.property

/-- The absolute residual of a smooth compact moving test is time-integrable
under the forward identity of `toda_row_link_moving_forward_adapter`. -/
theorem toda_row_link_absolute_residual_integrable (n : ℕ)
    (ψ : TodaState n → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hpos : ∀ y, 0 < ψ y)
    (μ : ℝ≥0 → Measure (TodaState (n+1) × TodaState n))
    (hp : ∀ t, IsProbabilityMeasure (μ t)) (T : ℝ≥0)
    (H : ℝ × (TodaState (n+1) × TodaState n) → ℝ) (hH : ContDiff ℝ ∞ H)
    (K : Set (TodaState (n+1) × TodaState n)) (hK : IsCompact K)
    (hz : ∀ t z, z ∉ K → H (t,z) = 0) :
    let U := TodaState (n+1)
    let V := TodaState n
    let X := fun j : Fin (n+2) => ((Pi.single j 1 : U), (0 : V))
    let Y := fun i : Fin (n+1) => ((0 : U), (Pi.single i 1 : V))
    let b := fun (p : U × V) (i : Fin (n+1)) => Real.exp (p.1 i.succ - p.2 i)
    let d : U × V → U := fun p => (Fin.snoc (b p) 0 : U) - Fin.cons 0 (b p)
    let γ := fun (y : V) (i : Fin (n+1)) => fderiv ℝ ψ y (Pi.single i 1) / ψ y
    let G := fun (f : U × V → ℝ) (p : U × V) =>
      (1/2 : ℝ) * ((∑ j, fderiv ℝ (fun q => fderiv ℝ f q (X j)) p (X j)) +
        ∑ i, fderiv ℝ (fun q => fderiv ℝ f q (Y i)) p (Y i)) +
      (∑ i, fderiv ℝ (fun q => fderiv ℝ f q (X i.castSucc)) p (Y i)) +
      (∑ j, d p j * fderiv ℝ f p (X j)) +
      ∑ i, γ p.2 i * (fderiv ℝ f p (Y i) + fderiv ℝ f p (X i.castSucc))
    let r := fun (p : ℝ × (U × V)) => fderiv ℝ H p (1,0) + G (fun z => H (p.1,z)) p.2
    (∀ f : U × V → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → ∀ q ≤ T,
      Integrable f (μ q) ∧ Integrable f (μ 0) ∧
      (∀ u : Iic q, Integrable (G f) (μ u.1)) ∧
      Integrable (fun u : Iic q => ∫ z, G f z ∂μ u.1) (occupationTimeMeasure q) ∧
      (∫ z, f z ∂μ q) - (∫ z, f z ∂μ 0) =
        ∫ u : Iic q, ∫ z, G f z ∂μ u.1 ∂occupationTimeMeasure q) →
    (∀ t, Integrable (fun z => |r (t,z)|) (μ t.toNNReal)) ∧
    IntervalIntegrable (fun t : ℝ => ∫ z, |r (t,z)| ∂μ t.toNNReal) volume 0 T := by
  classical
  intro U V X Y b d γ G r hstatic
  -- The moving derivative and full mixed generator are smooth and supported in K.
  obtain ⟨hD, _, hDz, _⟩ := toda_moving_test_time_derivative H hH K hK hz
  have hG := toda_moving_test_generator_smooth n ψ hψ hpos H hH
  have hr : ContDiff ℝ ∞ r := hD.add hG
  have hrz (t : ℝ) (z : U × V) (hzk : z ∉ K) : r (t,z) = 0 := by
    change fderiv ℝ H (t,z) (1,0) + G (fun p => H (t,p)) z = 0
    have hd : fderiv ℝ H (t,z) (1,0) = 0 := hDz t z hzk
    have hg : G (fun p => H (t,p)) z = 0 :=
      toda_row_link_generator_zero_outside n ψ (fun p => H (t,p))
        K hK.isClosed (hz t) z hzk
    rw [hd, hg, add_zero]
  apply toda_absolute_residual_time_integrable μ hp T r hr K hK hrz
  intro δ hδ
  let A : ℝ × (U × V) → ℝ := fun p => Real.sqrt (r p ^ 2 + δ ^ 2) - δ
  have ha := toda_smooth_abs_approximation r hr δ hδ
  have ha0 (t : ℝ) (z : U × V) (hzk : z ∉ K) : A (t,z) = 0 :=
    ha.2.1 (t,z) (hrz t z hzk)
  -- The accepted moving identity supplies an integrable primitive for A.
  let R : ℝ → ℝ := fun s => ∫ z,
    (fderiv ℝ A (s,z) (1,0) + G (fun y => A (s,y)) z) ∂μ s.toNNReal
  have hq (q : ℝ≥0) (hq : q ≤ T) :=
    toda_row_link_moving_forward_adapter n ψ hψ hpos μ hp q A ha.1 K hK ha0
      (fun f hf hfc v hv => hstatic f hf hfc v (hv.trans hq))
  have hforward (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
      (∫ z, A (t,z) ∂μ t.toNNReal) - (∫ z, A (0,z) ∂μ 0) =
        ∫ s in (0 : ℝ)..t, R s := by
    have ht' : t.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr ht.2
    have h := (hq t.toNNReal ht').2.2.2.2
    rw [Real.coe_toNNReal t ht.1] at h
    exact h
  let a : ℝ → ℝ := fun t => ∫ z, A (t,z) ∂μ t.toNNReal
  have hforward' : ∀ t ∈ Icc (0 : ℝ) T,
      a t - a 0 = ∫ s in (0 : ℝ)..t, R s := by
    simpa only [a, Real.toNNReal_of_nonpos (by norm_num : (0 : ℝ) ≤ 0)] using hforward
  exact toda_moving_forward_primitive_continuous T a R
    (hq T le_rfl).2.2.2.1 hforward'

/-- The endpoint estimate for two probability curves satisfying the static
identities of `toda_row_link_moving_forward_adapter` with the same initial law. -/
theorem toda_row_link_moving_endpoint_bound (n : ℕ)
    (ψ : TodaState n → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hpos : ∀ y, 0 < ψ y)
    (μ ν : ℝ≥0 → Measure (TodaState (n+1) × TodaState n))
    (hpμ : ∀ t, IsProbabilityMeasure (μ t)) (hpν : ∀ t, IsProbabilityMeasure (ν t))
    (hzero : μ 0 = ν 0) (T : ℝ≥0)
    (H : ℝ × (TodaState (n+1) × TodaState n) → ℝ) (hH : ContDiff ℝ ∞ H)
    (K : Set (TodaState (n+1) × TodaState n)) (hK : IsCompact K)
    (hz : ∀ t z, z ∉ K → H (t,z) = 0) :
    let U := TodaState (n+1)
    let V := TodaState n
    let X := fun j : Fin (n+2) => ((Pi.single j 1 : U), (0 : V))
    let Y := fun i : Fin (n+1) => ((0 : U), (Pi.single i 1 : V))
    let b := fun (p : U × V) (i : Fin (n+1)) => Real.exp (p.1 i.succ - p.2 i)
    let d : U × V → U := fun p => (Fin.snoc (b p) 0 : U) - Fin.cons 0 (b p)
    let γ := fun (y : V) (i : Fin (n+1)) => fderiv ℝ ψ y (Pi.single i 1) / ψ y
    let G := fun (f : U × V → ℝ) (p : U × V) =>
      (1/2 : ℝ) * ((∑ j, fderiv ℝ (fun q => fderiv ℝ f q (X j)) p (X j)) +
        ∑ i, fderiv ℝ (fun q => fderiv ℝ f q (Y i)) p (Y i)) +
      (∑ i, fderiv ℝ (fun q => fderiv ℝ f q (X i.castSucc)) p (Y i)) +
      (∑ j, d p j * fderiv ℝ f p (X j)) +
      ∑ i, γ p.2 i * (fderiv ℝ f p (Y i) + fderiv ℝ f p (X i.castSucc))
    let r := fun (t : ℝ) z => fderiv ℝ H (t,z) (1,0) + G (fun p => H (t,p)) z
    (∀ ρ : ℝ≥0 → Measure (U × V), (ρ = μ ∨ ρ = ν) →
      ∀ f : U × V → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → ∀ q ≤ T,
      Integrable f (ρ q) ∧ Integrable f (ρ 0) ∧
      (∀ u : Iic q, Integrable (G f) (ρ u.1)) ∧
      Integrable (fun u : Iic q => ∫ z, G f z ∂ρ u.1) (occupationTimeMeasure q) ∧
      (∫ z, f z ∂ρ q) - (∫ z, f z ∂ρ 0) =
        ∫ u : Iic q, ∫ z, G f z ∂ρ u.1 ∂occupationTimeMeasure q) →
    Integrable (fun z => H (T,z)) (μ T) ∧ Integrable (fun z => H (T,z)) (ν T) ∧
    (∀ t ∈ Icc (0 : ℝ) T, Integrable (r t) (μ t.toNNReal) ∧
      Integrable (r t) (ν t.toNNReal) ∧ Integrable (fun z => |r t z|) (μ t.toNNReal) ∧
      Integrable (fun z => |r t z|) (ν t.toNNReal)) ∧
    IntervalIntegrable (fun t => ∫ z, |r t z| ∂μ t.toNNReal) volume 0 T ∧
    IntervalIntegrable (fun t => ∫ z, |r t z| ∂ν t.toNNReal) volume 0 T ∧
    abs ((∫ z, H (T,z) ∂μ T) - ∫ z, H (T,z) ∂ν T) ≤
      (∫ t in (0 : ℝ)..T, ∫ z, |r t z| ∂μ t.toNNReal) +
      ∫ t in (0 : ℝ)..T, ∫ z, |r t z| ∂ν t.toNNReal := by
  classical
  intro U V X Y b d γ G r hstatic
  -- Apply the accepted moving identity to each curve and the same test.
  have hμ := toda_row_link_moving_forward_adapter n ψ hψ hpos μ hpμ T H hH K hK hz
    (hstatic μ (Or.inl rfl))
  have hν := toda_row_link_moving_forward_adapter n ψ hψ hpos ν hpν T H hH K hK hz
    (hstatic ν (Or.inr rfl))
  -- Smooth approximation supplies time integrability of each absolute residual.
  have haμ := toda_row_link_absolute_residual_integrable n ψ hψ hpos μ hpμ T H hH K hK hz
    (hstatic μ (Or.inl rfl))
  have haν := toda_row_link_absolute_residual_integrable n ψ hψ hpos ν hpν T H hH K hK hz
    (hstatic ν (Or.inr rfl))
  have hinit : (∫ z, H (0,z) ∂ν 0) = ∫ z, H (0,z) ∂μ 0 := by rw [hzero]
  have hbound := toda_forward_endpoint_pointwise_abs_bound T μ ν
    (∫ z, H (0,z) ∂μ 0) (∫ z, H (T,z) ∂μ T) (∫ z, H (T,z) ∂ν T) r
    hμ.2.2.1 hν.2.2.1 hμ.2.2.2.1 hν.2.2.2.1 haμ.2 haν.2
    hμ.2.2.2.2 (hinit ▸ hν.2.2.2.2)
  exact ⟨hμ.1, hν.1, fun t ht => ⟨hμ.2.2.1 t ht, hν.2.2.1 t ht,
    haμ.1 t, haν.1 t⟩, haμ.2, haν.2, hbound.2⟩

/-- Smooth compact terminal tests determine the endpoint laws if cutoff
residuals tend to zero, using `toda_row_link_moving_endpoint_bound` and
`measure_eq_of_smooth_compact_integrals`. -/
theorem toda_row_link_cutoff_comparison (n : ℕ)
    (ψ : TodaState n → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hpos : ∀ y, 0 < ψ y)
    (μ ν : ℝ≥0 → Measure (TodaState (n+1) × TodaState n))
    (hpμ : ∀ t, IsProbabilityMeasure (μ t)) (hpν : ∀ t, IsProbabilityMeasure (ν t))
    (hzero : μ 0 = ν 0) (T : ℝ≥0) :
    let U := TodaState (n+1)
    let V := TodaState n
    let X := fun j : Fin (n+2) => ((Pi.single j 1 : U), (0 : V))
    let Y := fun i : Fin (n+1) => ((0 : U), (Pi.single i 1 : V))
    let b := fun (p : U × V) (i : Fin (n+1)) => Real.exp (p.1 i.succ - p.2 i)
    let d : U × V → U := fun p => (Fin.snoc (b p) 0 : U) - Fin.cons 0 (b p)
    let γ := fun (y : V) (i : Fin (n+1)) => fderiv ℝ ψ y (Pi.single i 1) / ψ y
    let G := fun (f : U × V → ℝ) (p : U × V) =>
      (1/2 : ℝ) * ((∑ j, fderiv ℝ (fun q => fderiv ℝ f q (X j)) p (X j)) +
        ∑ i, fderiv ℝ (fun q => fderiv ℝ f q (Y i)) p (Y i)) +
      (∑ i, fderiv ℝ (fun q => fderiv ℝ f q (X i.castSucc)) p (Y i)) +
      (∑ j, d p j * fderiv ℝ f p (X j)) +
      ∑ i, γ p.2 i * (fderiv ℝ f p (Y i) + fderiv ℝ f p (X i.castSucc))
    (∀ ρ : ℝ≥0 → Measure (U × V), (ρ = μ ∨ ρ = ν) →
      ∀ f : U × V → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → ∀ q ≤ T,
      Integrable f (ρ q) ∧ Integrable f (ρ 0) ∧
      (∀ u : Iic q, Integrable (G f) (ρ u.1)) ∧
      Integrable (fun u : Iic q => ∫ z, G f z ∂ρ u.1) (occupationTimeMeasure q) ∧
      (∫ z, f z ∂ρ q) - (∫ z, f z ∂ρ 0) =
        ∫ u : Iic q, ∫ z, G f z ∂ρ u.1 ∂occupationTimeMeasure q) →
    (∀ f : U × V → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      ∃ (χ : ℕ → U × V → ℝ) (u : ℕ → ℝ × (U × V) → ℝ)
        (K : ℕ → Set (U × V)),
        (∀ k, ContDiff ℝ ∞ (χ k) ∧ ContDiff ℝ ∞ (u k) ∧ IsCompact (K k) ∧
          (∀ z, z ∉ K k → χ k z = 0) ∧ ∀ z, χ k z * u k (T,z) = f z) ∧
        Filter.Tendsto (fun k : ℕ =>
          let H := fun p : ℝ × (U × V) => χ k p.2 * u k p
          let r := fun (t : ℝ) z => fderiv ℝ H (t,z) (1,0) + G (fun p => H (t,p)) z
          (∫ t in (0 : ℝ)..T, ∫ z, |r t z| ∂μ t.toNNReal) +
          ∫ t in (0 : ℝ)..T, ∫ z, |r t z| ∂ν t.toNNReal) Filter.atTop (nhds 0)) →
    μ T = ν T := by
  classical
  intro U V X Y b d γ G hstatic hcut
  let := hpμ T
  let := hpν T
  -- Reduce equality of the probability measures to every smooth compact test.
  apply PathLaws.measure_eq_of_smooth_compact_integrals
  intro f hf hfc
  have hiμ : Integrable f (μ T) := hf.continuous.integrable_of_hasCompactSupport hfc
  have hiν : Integrable f (ν T) := hf.continuous.integrable_of_hasCompactSupport hfc
  refine ⟨hiμ, hiν, ?_⟩
  obtain ⟨χ, u, K, hk, hlim⟩ := hcut f hf hfc
  -- Apply the endpoint estimate to each compactly cut off moving test.
  have hbound (k : ℕ) : abs ((∫ z, f z ∂μ T) - ∫ z, f z ∂ν T) ≤
      (let H := fun p : ℝ × (U × V) => χ k p.2 * u k p
       let r := fun (t : ℝ) z => fderiv ℝ H (t,z) (1,0) + G (fun p => H (t,p)) z
       (∫ t in (0 : ℝ)..T, ∫ z, |r t z| ∂μ t.toNNReal) +
       ∫ t in (0 : ℝ)..T, ∫ z, |r t z| ∂ν t.toNNReal) := by
    obtain ⟨hχ, hu, hK, hz, ht⟩ := hk k
    let H : ℝ × (U × V) → ℝ := fun p => χ k p.2 * u k p
    have hH : ContDiff ℝ ∞ H := (hχ.comp contDiff_snd).mul hu
    have hHz (t : ℝ) (z : U × V) (hzk : z ∉ K k) : H (t,z) = 0 := by
      change χ k z * u k (t,z) = 0
      rw [hz z hzk, zero_mul]
    have he := toda_row_link_moving_endpoint_bound n ψ hψ hpos μ ν hpμ hpν hzero
      T H hH (K k) hK hHz hstatic
    have hterminal : (fun z => H (T,z)) = f := funext ht
    have hm : (∫ z, H (T,z) ∂μ T) = ∫ z, f z ∂μ T := by rw [hterminal]
    have hn : (∫ z, H (T,z) ∂ν T) = ∫ z, f z ∂ν T := by rw [hterminal]
    have hh := he.2.2.2.2.2
    rw [hm, hn] at hh
    exact hh
  -- Sending the nonnegative error to zero forces equality of the test integrals.
  have hz : abs ((∫ z, f z ∂μ T) - ∫ z, f z ∂ν T) ≤ 0 :=
    ge_of_tendsto hlim (Filter.Eventually.of_forall hbound)
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hz (abs_nonneg _)))

end PathLaws.Polymer.OCY
