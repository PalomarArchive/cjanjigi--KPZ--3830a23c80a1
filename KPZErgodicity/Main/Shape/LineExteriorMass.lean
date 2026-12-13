module

public import GaussianAnalysis.Estimates.ProjectedTilt
public import KPZErgodicity.Main.Data.LineDataEnvelopes
public import KPZErgodicity.Main.Shape.LineExteriorDomination
public import KPZErgodicity.Main.Shape.TiltedVelocityFromGreenShape

/-! # Exterior line-source mass -/

@[expose] public section

namespace KPZErgodicity
open AppendixC Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal

/-- The zero-boundary projection of the opposite-side tilt has a strictly smaller
half-rate than the positive source slope. This is the opposite-half-line rate
comparison for `Zf-bnd1.2`, using the projection in
`GaussianAnalysis.integral_gaussianPDFReal_mul_exp_le_of_subset_Iic`. -/
theorem opposite_line_projected_rate_lt (lam mu : ℝ)
    (hlam : 0 < lam) (hmu : -lam < mu) :
    mu * min 0 mu - (min 0 mu) ^ 2 / 2 < lam ^ 2 / 2 := by
  -- A nonnegative opposite tilt projects to zero.
  by_cases h : 0 ≤ mu
  · rw [min_eq_left h]
    nlinarith [sq_pos_of_pos hlam]
  -- A negative opposite tilt stays between minus the source slope and zero.
  · have hm : mu < 0 := lt_of_not_ge h
    rw [min_eq_right hm.le]
    nlinarith [
      mul_pos (show 0 < lam + mu by linarith) (show 0 < lam - mu by linarith)]

/-- The projected endpoint rate and its linear coefficient retain a strict gap
under small time and tilt perturbations. This is the endpoint-rate stability
for `Zf-bnd1.2`, using
`GaussianAnalysis.integral_gaussianPDFReal_mul_exp_le_of_subset_Icc`. -/
theorem endpoint_projected_rate_eventually (lam k : ℝ) (hk : k ≠ lam)
    (hbound : |k| < |lam| + 1) :
    ∀ᶠ q : ℝ × ℝ in nhds (0, 0),
      (1 + q.1) * ((lam + q.2) * (k / (1 + q.1)) -
        (k / (1 + q.1)) ^ 2 / 2) < lam ^ 2 / 2 - (k - lam) ^ 2 / 4 ∧
      |k / (1 + q.1)| < |lam| + 1 := by
  -- Both the normalized endpoint and its projected rate are continuous at zero.
  have hp : ContinuousAt (fun q : ℝ × ℝ => k / (1 + q.1)) (0, 0) := by
    fun_prop (disch := norm_num)
  have hr : ContinuousAt (fun q : ℝ × ℝ =>
      (1 + q.1) * ((lam + q.2) * (k / (1 + q.1)) -
        (k / (1 + q.1)) ^ 2 / 2)) (0, 0) := by
    fun_prop (disch := norm_num)
  -- At zero the square of the endpoint displacement supplies the margin.
  have hgap : lam * k - k ^ 2 / 2 < lam ^ 2 / 2 - (k - lam) ^ 2 / 4 := by
    have hs : 0 < (k - lam) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hk)
    nlinarith
  have hr' := hr.eventually (eventually_lt_nhds (show
    (1 + (0 : ℝ)) * ((lam + 0) * (k / (1 + 0)) - (k / (1 + 0)) ^ 2 / 2) <
      lam ^ 2 / 2 - (k - lam) ^ 2 / 4 by simpa using hgap))
  have hp' := hp.abs.eventually (eventually_lt_nhds (show
    |k / (1 + (0 : ℝ))| < |lam| + 1 by simpa using hbound))
  filter_upwards [hr', hp'] with q hq hq'
  simpa only [Prod.fst_zero, Prod.snd_zero, add_zero, div_one, one_mul] using And.intro hq hq'

/-- The opposite-half-line projected rate retains a positive gap and a bounded
linear coefficient under small time and tilt perturbations. This is the
zero-boundary stability step for `Zf-bnd1.2`, using
`GaussianAnalysis.integral_gaussianPDFReal_mul_exp_le_of_subset_Iic`. -/
theorem opposite_projected_rate_eventually (lam mu : ℝ)
    (hlam : 0 < lam) (hmu : -lam < mu) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ q : ℝ × ℝ in nhds (0, 0),
      (1 + q.1) * ((mu + q.2) * min 0 (mu + q.2) -
        (min 0 (mu + q.2)) ^ 2 / 2) < lam ^ 2 / 2 - γ ∧
      |min 0 (mu + q.2)| < |lam| + 1 := by
  -- The unperturbed projected rate has a strict gap.
  have hgap := opposite_line_projected_rate_lt lam mu hlam hmu
  let γ := (lam ^ 2 / 2 - (mu * min 0 mu - (min 0 mu) ^ 2 / 2)) / 2
  have hγ : 0 < γ := by dsimp [γ]; linarith
  refine ⟨γ, hγ, ?_⟩
  have hr0 : mu * min 0 mu - (min 0 mu) ^ 2 / 2 < lam ^ 2 / 2 - γ := by
    dsimp [γ]; linarith
  -- Projection at zero bounds the coefficient even for a large positive tilt.
  have hp0 : |min 0 mu| < |lam| + 1 := by
    rw [abs_of_pos hlam]
    by_cases hm : 0 ≤ mu
    · rw [min_eq_left hm, abs_zero]; linarith
    · have hm' : mu < 0 := lt_of_not_ge hm
      rw [min_eq_right hm'.le, abs_of_neg hm']; linarith
  have hp : ContinuousAt (fun q : ℝ × ℝ => min 0 (mu + q.2)) (0, 0) := by
    fun_prop
  have hr : ContinuousAt (fun q : ℝ × ℝ =>
      (1 + q.1) * ((mu + q.2) * min 0 (mu + q.2) -
        (min 0 (mu + q.2)) ^ 2 / 2)) (0, 0) := by
    fun_prop
  -- Continuity retains both strict bounds in one neighborhood.
  have hr' := hr.eventually (eventually_lt_nhds (show
    (1 + (0 : ℝ)) * ((mu + 0) * min 0 (mu + 0) -
      (min 0 (mu + 0)) ^ 2 / 2) < lam ^ 2 / 2 - γ by simpa using hr0))
  have hp' := hp.abs.eventually (eventually_lt_nhds (show
    |min 0 (mu + (0 : ℝ))| < |lam| + 1 by simpa using hp0))
  filter_upwards [hr', hp'] with q hq hq'
  exact ⟨hq, hq'⟩

private theorem uniform_of_eventually_nhds_zero (P : ℝ × ℝ → Prop)
    (hP : ∀ᶠ q : ℝ × ℝ in nhds (0, 0), P q) (C : ℝ) (hC : 0 ≤ C) :
    ∃ ε A : ℝ, 0 < ε ∧ 0 < A ∧
      ∀ a t e : ℝ, A ≤ a → |t| ≤ C → |e| < ε → P (t / a, e) := by
  -- A product ball gives one tolerance for both normalized time and tilt.
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hP
  let A := (C + 1) / ε + 1
  have hA : 0 < A := by dsimp [A]; positivity
  refine ⟨ε, A, hε, hA, ?_⟩
  intro a t e ha ht he
  have ha0 : 0 < a := lt_of_lt_of_le hA ha
  have htdiv : |t / a| < ε := by
    rw [abs_div, abs_of_pos ha0, div_lt_iff₀ ha0]
    have hAeq : ε * A = C + 1 + ε := by
      dsimp [A]; field_simp
    have hmul := mul_le_mul_of_nonneg_left ha hε.le
    rw [hAeq] at hmul
    nlinarith
  apply hball
  simpa only [Prod.dist_eq, Real.dist_eq, Prod.fst_zero, Prod.snd_zero,
    sub_zero, max_lt_iff] using And.intro htdiv he

/-- Uniform normalized endpoint rate for bounded terminal time, from the
endpoint projection in `GaussianAnalysis.integral_gaussianPDFReal_mul_exp_le_of_subset_Icc`
and `Zf-bnd1.2`. -/
theorem endpoint_projected_rate_uniform (lam k C : ℝ) (hk : k ≠ lam)
    (hbound : |k| < |lam| + 1) (hC : 0 ≤ C) :
    ∃ ε A : ℝ, 0 < ε ∧ 0 < A ∧ ∀ a t e : ℝ, A ≤ a → |t| ≤ C → |e| < ε →
      (1 + t / a) * ((lam + e) * (k / (1 + t / a)) -
        (k / (1 + t / a)) ^ 2 / 2) < lam ^ 2 / 2 - (k - lam) ^ 2 / 4 ∧
      |k / (1 + t / a)| < |lam| + 1 := by
  -- Use the product neighborhood uniformly over the compact time interval.
  exact uniform_of_eventually_nhds_zero _
    (endpoint_projected_rate_eventually lam k hk hbound) C hC

/-- Uniform normalized opposite-half-line rate for bounded terminal time, from
`GaussianAnalysis.integral_gaussianPDFReal_mul_exp_le_of_subset_Iic` and
`Zf-bnd1.2`. -/
theorem opposite_projected_rate_uniform (lam mu C : ℝ)
    (hlam : 0 < lam) (hmu : -lam < mu) (hC : 0 ≤ C) :
    ∃ γ ε A : ℝ, 0 < γ ∧ 0 < ε ∧ 0 < A ∧
      ∀ a t e : ℝ, A ≤ a → |t| ≤ C → |e| < ε →
      (1 + t / a) * ((mu + e) * min 0 (mu + e) -
        (min 0 (mu + e)) ^ 2 / 2) < lam ^ 2 / 2 - γ ∧
      |min 0 (mu + e)| < |lam| + 1 := by
  -- Keep the fixed gap while choosing a uniform time and tilt tolerance.
  obtain ⟨γ, hγ, hrate⟩ := opposite_projected_rate_eventually lam mu hlam hmu
  obtain ⟨ε, A, hε, hA, h⟩ := uniform_of_eventually_nhds_zero _ hrate C hC
  exact ⟨γ, ε, A, hγ, hε, hA, h⟩

/-- For a positive slope the lower interval and upper half-line projections
clamp to the cone endpoints uniformly for bounded terminal time. These are the
projections in `GaussianAnalysis.integral_gaussianPDFReal_mul_exp_le_of_subset_Icc`
and `GaussianAnalysis.integral_gaussianPDFReal_mul_exp_le_of_subset_Ici`, used
in `Zf-bnd1.2`. -/
theorem positive_cone_projections_uniform (lam δ C : ℝ)
    (hδ : 0 < δ) (hδlam : δ < lam) (hC : 0 ≤ C) :
    ∃ ε A : ℝ, 0 < ε ∧ 0 < A ∧ ∀ a t e : ℝ, A ≤ a → |t| ≤ C → |e| < ε →
      0 < 1 + t / a ∧
      max 0 (min ((lam - δ) / (1 + t / a)) (lam + e)) =
        (lam - δ) / (1 + t / a) ∧
      max ((lam + δ) / (1 + t / a)) (lam + e) =
        (lam + δ) / (1 + t / a) := by
  -- All four inequalities are strict at zero, so they persist nearby.
  have hs : ContinuousAt (fun q : ℝ × ℝ => 1 + q.1) (0, 0) := by fun_prop
  have hl : ContinuousAt (fun q : ℝ × ℝ =>
      (lam - δ) / (1 + q.1)) (0, 0) := by fun_prop (disch := norm_num)
  have hu : ContinuousAt (fun q : ℝ × ℝ =>
      (lam + δ) / (1 + q.1)) (0, 0) := by fun_prop (disch := norm_num)
  have he : ContinuousAt (fun q : ℝ × ℝ => lam + q.2) (0, 0) := by fun_prop
  have hs' := hs.neg.eventually (eventually_lt_nhds (show -(1 + (0 : ℝ)) < 0 by norm_num))
  have hl' := hl.neg.eventually (eventually_lt_nhds (show
    -((lam - δ) / (1 + (0 : ℝ))) < 0 by simp only [add_zero, div_one]; linarith))
  have hlo := (hl.sub he).eventually (eventually_lt_nhds (show
    (lam - δ) / (1 + (0 : ℝ)) - (lam + 0) < 0 by
      simp only [add_zero, div_one]; linarith))
  have hup := (he.sub hu).eventually (eventually_lt_nhds (show
    (lam + (0 : ℝ)) - (lam + δ) / (1 + 0) < 0 by
      simp only [add_zero, div_one]; linarith))
  have hnear : ∀ᶠ q : ℝ × ℝ in nhds (0, 0),
      0 < 1 + q.1 ∧
      max 0 (min ((lam - δ) / (1 + q.1)) (lam + q.2)) =
        (lam - δ) / (1 + q.1) ∧
      max ((lam + δ) / (1 + q.1)) (lam + q.2) =
        (lam + δ) / (1 + q.1) := by
    filter_upwards [hs', hl', hlo, hup] with q hs0 hl0 hlo0 hup0
    change -(1 + q.1) < 0 at hs0
    change -((lam - δ) / (1 + q.1)) < 0 at hl0
    change (lam - δ) / (1 + q.1) - (lam + q.2) < 0 at hlo0
    change (lam + q.2) - (lam + δ) / (1 + q.1) < 0 at hup0
    refine ⟨by linarith, ?_, ?_⟩
    · rw [min_eq_left (by linarith), max_eq_right (by linarith)]
    · exact max_eq_left (by linarith)
  -- A single large source time works for every terminal time in the compact set.
  exact uniform_of_eventually_nhds_zero _ hnear C hC


private theorem eventually_abs_source_ge (A : ℝ) :
    ∀ᶠ r : NegativeReal in negativeInfinity, A ≤ |(r : ℝ)| := by
  -- The real source times are eventually below the negative threshold.
  have h := (show Tendsto (fun r : NegativeReal => (r : ℝ)) negativeInfinity atBot
    from tendsto_comap).eventually (eventually_le_atBot (-A))
  filter_upwards [h] with r hr
  rw [abs_of_neg r.property]
  linarith only [hr]

private theorem exterior_green_budget (g : PositiveGreenFunction)
    (hshape : Tendsto (greenExpandingBoxError g 1) atTop (nhds 0))
    (C G ε : ℝ) (hG : 0 < G) (hε : 0 < ε) :
    ∃ ρ K : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ 2 * ρ < ε ∧ 2 * ρ ≤ G / 4 ∧
      (∀ (r u t y : ℝ) (hrt : r ≤ t),
        |greenShapeLogError g ⟨(r, u, t, y), hrt⟩| ≤
          ρ * (K + |r| + |u| + |t| + |y|)) ∧
      ∀ᶠ r : NegativeReal in negativeInfinity, ∀ t : ℝ, |t| ≤ C →
        ρ * (K + |t|) - t / 24 + 2 ≤ G / 4 * |(r : ℝ)| := by
  -- Split the rate margin between the two linear errors and constant factors.
  let ρ := min 1 (min ε G) / 8
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hρ1 : ρ ≤ 1 := by
    dsimp [ρ]
    linarith [min_le_left (1 : ℝ) (min ε G)]
  have hρle : 8 * ρ ≤ min ε G := by
    dsimp [ρ]
    linarith [min_le_right (1 : ℝ) (min ε G)]
  obtain ⟨K, _, hgreen⟩ := greenShapeLogError_le_coordinate_sum g hshape ρ hρ
  refine ⟨ρ, K, hρ, hρ1, ?_, ?_, hgreen, ?_⟩
  · linarith [hρle.trans (min_le_left ε G)]
  · linarith [hρle.trans (min_le_right ε G)]
  -- One source-time threshold absorbs the bounded terms and the sum of pieces.
  filter_upwards [eventually_abs_source_ge ((ρ * (K + C) + C / 24 + 2) / (G / 4))]
    with r hr t ht
  have hlarge := (div_le_iff₀ (show 0 < G / 4 by positivity)).mp hr
  have htime := mul_le_mul_of_nonneg_left (add_le_add_left ht K) hρ.le
  linarith only [hlarge, htime, (neg_le_abs t).trans ht]

private theorem abs_oriented_mul {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (u : ℝ) :
    |σ * u| = |u| := by
  rcases hσ with rfl | rfl <;> simp only [one_mul, neg_mul, abs_neg]

private theorem oriented_gaussian_integral (v : ℝ≥0) (y σ θ : ℝ)
    (hσ : σ = 1 ∨ σ = -1) (hv : v ≠ 0) (s : Set ℝ) :
    IntegrableOn (fun u => gaussianPDFReal y v u * Real.exp ((θ * σ) * u))
      ((fun u => σ * u) ⁻¹' s) ∧
    IntegrableOn (fun u => gaussianPDFReal (σ * y) v u * Real.exp (θ * u)) s ∧
    (∫ u in (fun u => σ * u) ⁻¹' s, gaussianPDFReal y v u * Real.exp ((θ * σ) * u)) =
      ∫ u in s, gaussianPDFReal (σ * y) v u * Real.exp (θ * u) := by
  refine ⟨(GaussianAnalysis.integrable_gaussianPDFReal_mul_exp hv y (θ * σ)).integrableOn,
    (GaussianAnalysis.integrable_gaussianPDFReal_mul_exp hv (σ * y) θ).integrableOn, ?_⟩
  -- Reflection preserves Lebesgue measure, and reflects both Gaussian coordinates.
  rcases hσ with rfl | rfl
  · simp only [one_mul, mul_one, preimage_id']
  · simp only [neg_mul, one_mul, mul_neg, mul_one]
    rw [← (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
      (Homeomorph.neg ℝ).measurableEmbedding
      (fun z => gaussianPDFReal (-y) v z * Real.exp (θ * z)) s]
    apply integral_congr_ae
    filter_upwards [] with u
    change gaussianPDFReal y v u * Real.exp (-(θ * u)) =
      gaussianPDFReal (-y) v (-u) * Real.exp (θ * -u)
    rw [mul_neg]
    have hsq : (-u - -y) ^ 2 = (u - y) ^ 2 := by ring
    simp only [gaussianPDFReal_def, hsq]

private theorem projected_exterior_piece
    (g : PositiveGreenFunction) (r t y : ℝ) (hrt : r < t)
    (f : ℝ → ℝ) (hf : Measurable f) (hpos : ∀ u, 0 < f u)
    (σ L G ρ K : ℝ) (hσ : σ = 1 ∨ σ = -1) (hρ : ρ ≤ 1) (hsmall : 2 * ρ ≤ G / 4)
    (hgreen : ∀ u, |greenShapeLogError g ⟨(r, u, t, y), hrt.le⟩| ≤
      ρ * (K + |r| + |u| + |t| + |y|))
    (habsorb : ρ * (K + |t|) - t / 24 + 2 ≤ G / 4 * |r|)
    (s : Set ℝ) (hs : MeasurableSet s) (θ₀ b p : ℝ)
    (habs : ∀ z ∈ s, |z| = b * z)
    (hdata : ∀ u, σ * u ∈ s → Real.log (f u) ≤ θ₀ * (σ * u) + ρ * (|r| + |u|))
    (hr : r < 0) (hrate : (t - r) * ((θ₀ + 2 * ρ * b) * p - p ^ 2 / 2) ≤
      (L ^ 2 / 2 - G) * |r|) (hp : |p| ≤ L + 1)
    (hmoment : let v : ℝ≥0 := ⟨t - r, sub_nonneg.mpr hrt.le⟩
      IntegrableOn (fun z => gaussianPDFReal (σ * y) v z * Real.exp ((θ₀ + 2 * ρ * b) * z)) s ∧
      (∫ z in s, gaussianPDFReal (σ * y) v z * Real.exp ((θ₀ + 2 * ρ * b) * z)) ≤
        Real.exp ((t - r) * ((θ₀ + 2 * ρ * b) * p - p ^ 2 / 2) + p * (σ * y))) :
    IntegrableOn (fun u => green g.1 r u t y hrt * f u) ((fun u => σ * u) ⁻¹' s) ∧
    (∫ u in (fun u => σ * u) ⁻¹' s, green g.1 r u t y hrt * f u) ≤
      Real.exp ((L ^ 2 / 2 - 1 / 24 - G / 2) * |r| + (L + 2) * |y| - 2) := by
  let θ := θ₀ + 2 * ρ * b
  let B := ρ * (K + |t|) + 2 * ρ * |r| + ρ * |y|
  -- Combine the two log envelopes into the affine bound on this source piece.
  have hlog (u : ℝ) (hu : u ∈ (fun u => σ * u) ⁻¹' s) :
      greenShapeLogError g ⟨(r, u, t, y), hrt.le⟩ + Real.log (f u) ≤ B + (θ * σ) * u := by
    have huabs := habs (σ * u) hu
    rw [abs_oriented_mul hσ] at huabs
    have hd := hdata u hu
    have hg := (le_abs_self _).trans (hgreen u)
    rw [huabs] at hd hg
    dsimp [B, θ]
    linarith only [hd, hg]
  obtain ⟨hi, hbound, _⟩ := line_exterior_integral_le_gaussian_tilt g r t y B (θ * σ) hrt
    _ (hs.preimage (by fun_prop)) f hf hpos hlog
  -- Reflect the Gaussian moment and control the projected linear term.
  let v : ℝ≥0 := ⟨t - r, sub_nonneg.mpr hrt.le⟩
  have hv : v ≠ 0 := NNReal.coe_ne_zero.mp (sub_ne_zero.mpr hrt.ne')
  change _ ≤ Real.exp (B - (t - r) / 24) *
    (∫ u in (fun u => σ * u) ⁻¹' s, gaussianPDFReal y v u * Real.exp ((θ * σ) * u)) at hbound
  rw [(oriented_gaussian_integral v y σ θ hσ hv s).2.2] at hbound
  have hlinear : p * (σ * y) ≤ (L + 1) * |y| :=
    (le_abs_self _).trans (by
      rw [abs_mul, abs_oriented_mul hσ]
      exact mul_le_mul_of_nonneg_right hp (abs_nonneg y))
  refine ⟨hi, hbound.trans ?_⟩
  calc
    _ ≤ Real.exp (B - (t - r) / 24) * Real.exp
        ((t - r) * (θ * p - p ^ 2 / 2) + p * (σ * y)) :=
      mul_le_mul_of_nonneg_left hmoment.2 (Real.exp_nonneg _)
    _ ≤ _ := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hsource := mul_le_mul_of_nonneg_right hsmall (abs_nonneg r)
      have hterminal := mul_le_mul_of_nonneg_right hρ (abs_nonneg y)
      rw [one_mul] at hterminal
      have hrabs : r = -|r| := by rw [abs_of_neg hr, neg_neg]
      dsimp [B, θ]
      linarith only [habsorb, hrate, hlinear, hsource, hterminal, hrabs]

private theorem exterior_union_bound {F : ℝ → ℝ} {s t : Set ℝ} {x y : ℝ}
    (hst : Disjoint s t) (ht : MeasurableSet t)
    (hsF : IntegrableOn F s ∧ (∫ u in s, F u) ≤ x)
    (htF : IntegrableOn F t ∧ (∫ u in t, F u) ≤ y) :
    IntegrableOn F (s ∪ t) ∧ (∫ u in s ∪ t, F u) ≤ x + y := by
  -- Add the integrals over the disjoint measurable pieces.
  refine ⟨integrableOn_union.mpr ⟨hsF.1, htF.1⟩, ?_⟩
  rw [setIntegral_union hst ht hsF.1 htF.1]
  exact add_le_add hsF.2 htF.2

private theorem exterior_sum_le (X : ℝ) :
    Real.exp (X - 2) + Real.exp (X - 2) + Real.exp (X - 2) ≤ Real.exp X := by
  -- The constant reserved in each exponent absorbs at most three pieces.
  have hthree : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
  rw [show Real.exp X = Real.exp (X - 2) * Real.exp 2 by rw [← Real.exp_add]; ring_nf]
  linarith only [mul_le_mul_of_nonneg_left hthree (Real.exp_nonneg (X - 2))]

private theorem duration_coordinates {r t : ℝ} (hr : r < 0) :
    let a := |r|
    t - r = a * (1 + t / a) ∧ ∀ k : ℝ, k * a / (t - r) = k / (1 + t / a) := by
  -- Divide all velocity endpoints by the actual duration, using the same time ratio.
  dsimp
  have ha : |r| ≠ 0 := (abs_pos.mpr hr.ne).ne'
  have hT : t - r = |r| * (1 + t / |r|) := by
    rw [mul_add, mul_one, mul_div_cancel₀ _ ha, abs_of_neg hr]
    ring
  exact ⟨hT, fun k => by rw [hT, mul_comm k, mul_div_mul_left _ _ ha]⟩

private theorem projected_rate_at_duration {a t T θ p R : ℝ}
    (ha : 0 ≤ a) (hT : T = a * (1 + t / a))
    (h : (1 + t / a) * (θ * p - p ^ 2 / 2) ≤ R) :
    T * (θ * p - p ^ 2 / 2) ≤ R * a := by
  -- Undo the normalization by the magnitude of the source time.
  rw [hT, mul_assoc, mul_comm R]
  exact mul_le_mul_of_nonneg_left h ha

/-- The mass from outside a suitably narrow source cone has a strict exponential
rate gap, uniformly over compact terminal times and unrestricted terminal positions.
Source: KM-E12/KM-E13, `Zf-bnd1`, `Zf-bnd2` and `l2p-bnds`. -/
theorem line_exterior_mass (g : PositiveGreenFunction)
    (hshape : Tendsto (greenExpandingBoxError g 1) atTop (nhds 0))
    (f : InitialDatum) (lam : ℝ) (hf : f ∈ initialDataClass lam)
    (C δ : ℝ) (hC : 0 < C) (hδ : 0 < δ) :
    ∃ d γ : ℝ, 0 < d ∧ d ≤ δ ∧ 0 < γ ∧
      ∀ᶠ r : NegativeReal in negativeInfinity, ∀ t y : ℝ, |t| ≤ C →
        ∀ hrt : (r : ℝ) < t,
          IntegrableOn (fun u => green g.1 r u t y hrt * (f ⟨r, r.property.le⟩ u : ℝ))
            (Icc ((lam - d) * |(r : ℝ)|) ((lam + d) * |(r : ℝ)|))ᶜ volume ∧
          (∫ u in (Icc ((lam - d) * |(r : ℝ)|) ((lam + d) * |(r : ℝ)|))ᶜ,
            green g.1 r u t y hrt * (f ⟨r, r.property.le⟩ u : ℝ)) ≤
            Real.exp ((lam ^ 2 / 2 - 1 / 24 - γ) * |(r : ℝ)| + (|lam| + 2) * |y|) := by
  by_cases hlam : lam = 0
  · subst lam
    -- At zero, both tails have the rate at the same outward endpoint after reflection.
    obtain ⟨δ₀, _, hδ₀, _, henv⟩ :=
      KPZFormalization.initial_data_class_zero_line_envelopes f 0 hf rfl
    let d := min δ (min δ₀ (1 / 2))
    have hd : 0 < d := by dsimp [d]; positivity
    have hd₀ : d ≤ δ₀ := (min_le_right _ _).trans (min_le_left _ _)
    have hd1 : |d| < |(0 : ℝ)| + 1 := by
      rw [abs_of_pos hd, abs_zero, zero_add]
      linarith [(min_le_right δ _).trans (min_le_right δ₀ (1 / 2 : ℝ))]
    let G := d ^ 2 / 4
    have hG : 0 < G := by dsimp [G]; positivity
    obtain ⟨ε, A, hε, _, hrate⟩ := endpoint_projected_rate_uniform 0 d C hd.ne' hd1 hC.le
    obtain ⟨ρ, K, hρ, hρ1, htol, hsmall, hgreen, habsorb⟩ :=
      exterior_green_budget g hshape C G (min ε (d / 2)) hG (by positivity)
    refine ⟨d, G / 2, hd, min_le_left _ _, by positivity, ?_⟩
    filter_upwards [henv d hd hd₀ ρ hρ, eventually_abs_source_ge (max A C), habsorb]
      with r hdatum hlarge hbudget t y ht hrt
    let a := |(r : ℝ)|
    let v : ℝ≥0 := ⟨t - r, sub_nonneg.mpr hrt.le⟩
    let F (u : ℝ) := green g.1 r u t y hrt * (f ⟨r, r.property.le⟩ u : ℝ)
    let X := ((0 : ℝ) ^ 2 / 2 - 1 / 24 - G / 2) * a + (0 + 2) * |y|
    have ha : 0 < a := abs_pos.mpr r.property.ne
    have hv : v ≠ 0 := NNReal.coe_ne_zero.mp (sub_ne_zero.mpr hrt.ne')
    obtain ⟨hT, hend⟩ := duration_coordinates (t := t) r.property
    have htime : 1 + t / a ≤ 2 := by
      have hta : t / a ≤ 1 := (div_le_iff₀ ha).2 (by
        simpa only [one_mul] using (le_abs_self t).trans (ht.trans ((le_max_right A C).trans hlarge)))
      linarith only [hta]
    have hposTime : 0 < 1 + t / a := by
      have hprod : 0 < a * (1 + t / a) := by rw [← hT]; exact sub_pos.mpr hrt
      exact pos_of_mul_pos_right hprod ha.le
    let p := d / (1 + t / a)
    have hclamp : max (d * a / (v : ℝ)) (0 + 2 * ρ * 1) = p := by
      rw [show (v : ℝ) = t - r from rfl, hend, max_eq_left]
      simp only [zero_add, mul_one]
      apply (le_div_iff₀ hposTime).2
      have hle := mul_le_mul_of_nonneg_left htime (show 0 ≤ 2 * ρ by positivity)
      linarith [htol.trans_le (min_le_right ε (d / 2))]
    obtain ⟨hR, hp⟩ := hrate a t (2 * ρ) ((le_max_left _ _).trans hlarge) ht (by
      rw [abs_of_pos (by positivity : 0 < 2 * ρ)]
      exact htol.trans_le (min_le_left _ _))
    -- Apply the right half-line bound in each orientation, with the datum tail envelope.
    have hhalf (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
        IntegrableOn F ((fun u => σ * u) ⁻¹' Ioi (d * a)) ∧
        (∫ u in (fun u => σ * u) ⁻¹' Ioi (d * a), F u) ≤ Real.exp (X - 2) := by
      have hm := GaussianAnalysis.integral_gaussianPDFReal_mul_exp_le_of_subset_Ici hv
        (σ * y) (0 + 2 * ρ * 1) (d * a) measurableSet_Ioi Ioi_subset_Ici_self
      dsimp only at hm
      rw [hclamp] at hm
      have hR' : (1 + t / a) * ((0 + 2 * ρ * 1) * p - p ^ 2 / 2) ≤ 0 ^ 2 / 2 - G := by
        simpa only [mul_one, sub_zero] using hR.le
      refine projected_exterior_piece g r t y hrt _ (measurable_subtype_coe.comp (hf.1 _))
        (fun u => (f ⟨r, r.property.le⟩ u).property) σ 0 G ρ K hσ hρ1 hsmall
        (fun u => hgreen r u t y hrt.le) (hbudget t ht) _ measurableSet_Ioi 0 1 p
        (fun z hz => by rw [one_mul, abs_of_nonneg ((mul_nonneg hd.le ha.le).trans hz.le)])
        ?_ r.property (projected_rate_at_duration ha.le hT hR') (by simpa only [abs_zero] using hp.le) hm
      intro u hu
      simp only [zero_mul, zero_add]
      exact hdatum.2.1 u (by simpa only [abs_oriented_mul hσ] using
        (show d * a ≤ |σ * u| from hu.le.trans (le_abs_self _)))
    -- The two reflected open tails are the exact complement of the closed cone.
    have hl := hhalf (-1) (Or.inr rfl)
    have hu := hhalf 1 (Or.inl rfl)
    have hleft : (fun u : ℝ => -1 * u) ⁻¹' Ioi (d * a) = Iio (-d * a) := by
      ext u
      simp only [mem_preimage, mem_Ioi, mem_Iio, neg_mul, one_mul, lt_neg]
    rw [hleft] at hl
    simp only [one_mul, preimage_id'] at hu
    have huN := exterior_union_bound
      ((Iio_disjoint_Ici (show -d * a ≤ d * a by nlinarith [mul_nonneg hd.le ha.le])).mono_right
        Ioi_subset_Ici_self) measurableSet_Ioi hl hu
    have hset : (Icc ((0 - d) * a) ((0 + d) * a))ᶜ = Iio (-d * a) ∪ Ioi (d * a) := by
      ext u
      simp only [zero_sub, zero_add, mem_compl_iff, mem_Icc, not_and_or, not_le, mem_union,
        mem_Iio, mem_Ioi]
    rw [hset, abs_zero]
    exact ⟨huN.1, huN.2.trans ((le_add_of_nonneg_right (Real.exp_nonneg _)).trans
      (exterior_sum_le X))⟩
  · -- Orient both coordinates so the matching side has positive slope.
    let L := |lam|
    let σ : ℝ := if 0 ≤ lam then 1 else -1
    have hL : 0 < L := abs_pos.mpr hlam
    have hσ : σ = 1 ∨ σ = -1 := by dsimp [σ]; split <;> simp
    have hσne : σ ≠ 0 := by rcases hσ with h | h <;> rw [h] <;> norm_num
    have hσlam : σ * lam = L := by
      by_cases h : 0 ≤ lam
      · simp only [σ, L, ite_eq_left h, one_mul, abs_of_nonneg h]
      · simp only [σ, L, ite_eq_right h, neg_mul, one_mul, abs_of_neg (lt_of_not_ge h)]
    have horient (x u : ℝ) : (σ * x) * (σ * u) = x * u := by
      rcases hσ with h | h <;> rw [h] <;> ring
    obtain ⟨δ₀, μ, hδ₀, hδL, hμ, henv⟩ :=
      KPZFormalization.initial_data_class_nonzero_line_envelopes f lam hf hlam
    let d := min δ (min δ₀ (1 / 2))
    have hd : 0 < d := by dsimp [d]; positivity
    have hd₀ : d ≤ δ₀ := (min_le_right _ _).trans (min_le_left _ _)
    have hdL := hd₀.trans_lt hδL
    have hd1 : d < 1 := by
      linarith [(min_le_right δ _).trans (min_le_right δ₀ (1 / 2 : ℝ))]
    let m := σ * μ
    have hm : -L < m := by
      have h := (lt_div_iff₀ hL).mp (show -1 < m / L by
        simpa only [m, ← hσlam, mul_div_mul_left _ _ hσne] using hμ)
      linarith
    -- Choose one margin and tolerance for the two cone endpoints and the opposite half-line.
    obtain ⟨εl, Al, hεl, _, hlow⟩ := endpoint_projected_rate_uniform L (L - d) C
      (by linarith) (by rw [abs_of_pos (sub_pos.mpr hdL), abs_of_pos hL]; linarith) hC.le
    obtain ⟨εu, Au, hεu, _, hupp⟩ := endpoint_projected_rate_uniform L (L + d) C
      (by linarith) (by rw [abs_of_pos (add_pos hL hd), abs_of_pos hL]; linarith) hC.le
    obtain ⟨Go, εo, Ao, hGo, hεo, _, hopp⟩ := opposite_projected_rate_uniform L m C hL hm hC.le
    obtain ⟨εp, Ap, hεp, _, hproj⟩ := positive_cone_projections_uniform L d C hd hdL hC.le
    let G := min (d ^ 2 / 4) Go
    have hG : 0 < G := by dsimp [G]; positivity
    obtain ⟨ρ, K, hρ, hρ1, htol, hsmall, hgreen, habsorb⟩ :=
      exterior_green_budget g hshape C G (min εl (min εu (min εo εp))) hG (by positivity)
    simp only [lt_min_iff] at htol
    refine ⟨d, G / 2, hd, min_le_left _ _, by positivity, ?_⟩
    filter_upwards [henv d hd hd₀ ρ hρ, eventually_abs_source_ge (max Al (max Au (max Ao Ap))),
      habsorb] with r hdatum hlarge hbudget t y ht hrt
    simp only [max_le_iff] at hlarge
    let a := |(r : ℝ)|
    let v : ℝ≥0 := ⟨t - r, sub_nonneg.mpr hrt.le⟩
    let l := (L - d) * a
    let u := (L + d) * a
    let X := (L ^ 2 / 2 - 1 / 24 - G / 2) * a + (L + 2) * |y|
    have ha : 0 < a := abs_pos.mpr r.property.ne
    have hv : v ≠ 0 := NNReal.coe_ne_zero.mp (sub_ne_zero.mpr hrt.ne')
    have hl : 0 ≤ l := mul_nonneg (sub_nonneg.mpr hdL.le) ha.le
    have hlu : l ≤ u := mul_le_mul_of_nonneg_right (by linarith) ha.le
    obtain ⟨hT, hend⟩ := duration_coordinates (t := t) r.property
    have he : 0 < 2 * ρ := by positivity
    obtain ⟨_, hpl, hpu⟩ := hproj a t (2 * ρ) hlarge.2.2.2 ht
      (by simpa only [abs_of_pos he] using htol.2.2.2)
    obtain ⟨hRl, hLl⟩ := hlow a t (2 * ρ) hlarge.1 ht (by simpa only [abs_of_pos he] using htol.1)
    obtain ⟨hRu, hLu⟩ := hupp a t (2 * ρ) hlarge.2.1 ht (by simpa only [abs_of_pos he] using htol.2.1)
    obtain ⟨hRo, hLo⟩ := hopp a t (-(2 * ρ)) hlarge.2.2.1 ht
      (by simpa only [abs_neg, abs_of_pos he] using htol.2.2.1)
    let pl := (L - d) / (1 + t / a)
    let pu := (L + d) / (1 + t / a)
    let po := min 0 (m + -(2 * ρ))
    -- The matching-sign envelope applies at and beyond either oriented endpoint.
    have hdist (z : ℝ) : |z / (r : ℝ) + lam| = |σ * z / a - L| := by
      rw [← abs_oriented_mul hσ (z / (r : ℝ) + lam), mul_add, ← mul_div_assoc, hσlam,
        show (r : ℝ) = -a by dsimp only [a]; rw [abs_of_neg r.property, neg_neg], div_neg]
      rw [show -(σ * z / a) + L = -(σ * z / a - L) by ring, abs_neg]
    have hmatch (z : ℝ) (hz : 0 ≤ σ * z) (hdz : d ≤ |σ * z / a - L|) :
        Real.log (f ⟨r, r.property.le⟩ z : ℝ) ≤ L * (σ * z) + ρ * (a + |z|) := by
      rw [← hσlam, horient]
      apply hdatum.2.2.1 z
      · rw [← horient lam z, hσlam]
        exact mul_nonneg hL.le hz
      · rwa [hdist]
    have hslice := measurable_subtype_coe.comp (hf.1 ⟨r, r.property.le⟩)
    have hdatumPos (z : ℝ) := (f ⟨r, r.property.le⟩ z).property
    have hpiece := projected_exterior_piece g r t y hrt _ hslice hdatumPos
      σ L G ρ K hσ hρ1 hsmall (fun z => hgreen r z t y hrt.le) (hbudget t ht)
    -- The two matching projections clamp to the endpoints at variance t-r.
    have hml := GaussianAnalysis.integral_gaussianPDFReal_mul_exp_le_of_subset_Icc hv
      (σ * y) (L + 2 * ρ * 1) 0 l hl measurableSet_Ico Ico_subset_Icc_self
    have hmu := GaussianAnalysis.integral_gaussianPDFReal_mul_exp_le_of_subset_Ici hv
      (σ * y) (L + 2 * ρ * 1) u measurableSet_Ioi Ioi_subset_Ici_self
    dsimp only at hml hmu
    rw [mul_one, zero_div, show l / (v : ℝ) = pl from hend _, hpl, show (v : ℝ) = t - r from rfl] at hml
    rw [mul_one, show u / (v : ℝ) = pu from hend _, hpu, show (v : ℝ) = t - r from rfl] at hmu
    have hrEnd (k : ℝ) (hk : (k - L) ^ 2 = d ^ 2) {p : ℝ}
        (h : (1 + t / a) * ((L + 2 * ρ) * p - p ^ 2 / 2) < L ^ 2 / 2 - (k - L) ^ 2 / 4) :
        (t - r) * ((L + 2 * ρ * 1) * p - p ^ 2 / 2) ≤ (L ^ 2 / 2 - G) * a := by
      rw [mul_one]
      rw [hk] at h
      exact projected_rate_at_duration ha.le hT
        (h.le.trans (sub_le_sub_left (min_le_left _ _) _))
    have hleft := hpiece (Ico 0 l) measurableSet_Ico L 1 pl
      (fun z hz => by rw [one_mul, abs_of_nonneg hz.1])
      (fun z hz => hmatch z hz.1 (by
        have hz' := (div_le_iff₀ ha).2 hz.2.le
        linarith [neg_le_abs (σ * z / a - L)]))
      r.property (hrEnd (L - d) (by ring) hRl) (by simpa only [abs_of_pos hL] using hLl.le) (by simpa only [mul_one, v, pl] using hml)
    have hright := hpiece (Ioi u) measurableSet_Ioi L 1 pu
      (fun z hz => by rw [one_mul, abs_of_nonneg ((hl.trans hlu).trans hz.le)])
      (fun z hz => hmatch z ((hl.trans hlu).trans hz.le) (by
        have hz' := (le_div_iff₀ ha).2 hz.le
        linarith [le_abs_self (σ * z / a - L)]))
      r.property (hrEnd (L + d) (by ring) hRu) (by simpa only [abs_of_pos hL] using hLu.le) (by simpa only [mul_one, v, pu] using hmu)
    -- The opposite projection clamps at zero and keeps the witness-dependent gap.
    have hmo := GaussianAnalysis.integral_gaussianPDFReal_mul_exp_le_of_subset_Iic hv
      (σ * y) (m + 2 * ρ * (-1)) 0 measurableSet_Iio Iio_subset_Iic_self
    dsimp only at hmo
    rw [zero_div, mul_neg, mul_one, show (v : ℝ) = t - r from rfl] at hmo
    have hRop : (t - r) * ((m + 2 * ρ * (-1)) * po - po ^ 2 / 2) ≤
        (L ^ 2 / 2 - G) * a := by
      rw [mul_neg, mul_one]
      exact projected_rate_at_duration ha.le hT
        (hRo.le.trans (sub_le_sub_left (min_le_right _ _) _))
    have hother := hpiece (Iio 0) measurableSet_Iio m (-1) po
      (fun z hz => by rw [neg_mul, one_mul, abs_of_neg hz])
      (fun z hz => by
        dsimp only [m]
        rw [horient]
        apply hdatum.2.2.2 z
        rw [← horient lam z, hσlam]
        exact mul_nonpos_of_nonneg_of_nonpos hL.le hz.le)
      r.property hRop (by simpa only [abs_of_pos hL] using hLo.le) (by simpa only [mul_neg, mul_one, v, po] using hmo)
    -- The disjoint pieces cover the exterior, with zero assigned to the matching interval.
    have hd₁ : Disjoint (Iio (0 : ℝ)) (Ico 0 l) :=
      (Iio_disjoint_Ici le_rfl).mono_right Ico_subset_Ici_self
    have hsum := exterior_union_bound (hd₁.preimage (fun z => σ * z))
      (measurableSet_Ico.preimage (by fun_prop)) hother hleft
    rw [← preimage_union, Iio_union_Ico_eq_Iio hl] at hsum
    have hd₂ : Disjoint (Iio l) (Ioi u) := (Iio_disjoint_Ici hlu).mono_right Ioi_subset_Ici_self
    have hsum := exterior_union_bound (hd₂.preimage (fun z => σ * z))
      (measurableSet_Ioi.preimage (by fun_prop)) hsum hright
    rw [← preimage_union] at hsum
    have hset : (fun z => σ * z) ⁻¹' (Iio l ∪ Ioi u) =
        (Icc ((lam - d) * a) ((lam + d) * a))ᶜ := by
      ext z
      simp only [mem_preimage, mem_compl_iff, mem_Icc, not_and_or, not_le, mem_union, mem_Iio, mem_Ioi]
      rcases hσ with h | h
      · have hL' : L = lam := by simpa only [h, one_mul] using hσlam.symm
        simp only [h, hL', l, u, one_mul]
      · have hL' : L = -lam := by simpa only [h, neg_mul, one_mul] using hσlam.symm
        simp only [h, l, u, hL', neg_mul, one_mul]
        rw [neg_lt, lt_neg, show -((-lam - d) * a) = (lam + d) * a by ring,
          show -((-lam + d) * a) = (lam - d) * a by ring, or_comm]
    rw [hset] at hsum
    exact ⟨hsum.1, hsum.2.trans (by simpa only [X, L, sq_abs] using exterior_sum_le X)⟩

end KPZErgodicity
