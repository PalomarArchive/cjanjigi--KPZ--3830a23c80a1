module

public import KPZErgodicity.Main.Busemann.BrownianRatioBracket
public import KPZErgodicity.Main.Green.BrownianRayGap
public import KPZErgodicity.Main.Green.StationaryRationalExit

@[expose] public section

namespace KPZErgodicity

-- Clearing the positive denominators gives monotonicity of the bounded readout.
private theorem bounded_readout_mono (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) :
    a / (1 + a) ≤ b / (1 + b) := by
  apply (div_le_div_iff₀ (by linarith : 0 < 1 + a) (by linarith : 0 < 1 + b)).2
  nlinarith only [hab]

-- Cancellation leaves a nonnegative product, without dividing by 1 - j.
private theorem bounded_readout_loss (q j : ℝ) (hq : 0 ≤ q) (hj : 0 ≤ j)
    (hjone : j ≤ 1) : q / (1 + q) - ((1 - j) * q) / (1 + (1 - j) * q) ≤ j := by
  have hqj : 0 ≤ (1 - j) * q := mul_nonneg (by linarith) hq
  have hd : 0 < (1 + q) * (1 + (1 - j) * q) := mul_pos (by linarith) (by linarith)
  -- Cancel after clearing the positive denominators.
  have he : q / (1 + q) - ((1 - j) * q) / (1 + (1 - j) * q) =
      j * q / ((1 + q) * (1 + (1 - j) * q)) := by
    field_simp [ne_of_gt (show 0 < 1 + q by linarith), ne_of_gt (show 0 < 1 + q - q * j by nlinarith [hqj])]
    ring_nf
    field_simp [ne_of_gt (show 0 < 1 + q - q * j by nlinarith [hqj])]
    ring
  rw [he]
  apply (div_le_iff₀ hd).2
  -- The remaining difference is a nonnegative product.
  have hh : 0 ≤ j * (1 + (1 - j) * q + (1 - j) * q ^ 2) :=
    mul_nonneg hj (by positivity)
  nlinarith only [hh]

/-- The bounded readout form of `brownian_start_ratio_exit_bracket`, with
exterior fractions in `[0,1]`. The shared ray gap controls both copies. -/
theorem brownian_shared_noise_bounded_bracket
    (lo hi r₁ r₂ j₁x j₁y j₂x j₂y : ℝ)
    (hlo : 0 ≤ lo) (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂)
    (hj₁x : 0 ≤ j₁x ∧ j₁x ≤ 1) (hj₁y : 0 ≤ j₁y ∧ j₁y ≤ 1)
    (hj₂x : 0 ≤ j₂x ∧ j₂x ≤ 1) (hj₂y : 0 ≤ j₂y ∧ j₂y ≤ 1)
    (hl₁ : lo * (1 - j₁x) ≤ r₁) (hu₁ : r₁ * (1 - j₁y) ≤ hi)
    (hl₂ : lo * (1 - j₂x) ≤ r₂) (hu₂ : r₂ * (1 - j₂y) ≤ hi) :
    |r₁ / (1 + r₁) - r₂ / (1 + r₂)| ≤
      (hi / (1 + hi) - lo / (1 + lo)) + j₁x + j₁y + j₂x + j₂y := by
  -- Apply the readout to the four original inequalities and retain their losses.
  have lower (r j : ℝ) (hj : 0 ≤ j ∧ j ≤ 1) (h : lo * (1 - j) ≤ r) :
      lo / (1 + lo) - j ≤ r / (1 + r) := by
    have hm := bounded_readout_mono ((1 - j) * lo) r
      (mul_nonneg (by linarith) hlo) (by nlinarith only [h])
    have hd := bounded_readout_loss lo j hlo hj.1 hj.2
    linarith only [hm, hd]
  have upper (r j : ℝ) (hr : 0 ≤ r) (hj : 0 ≤ j ∧ j ≤ 1)
      (h : r * (1 - j) ≤ hi) : r / (1 + r) ≤ hi / (1 + hi) + j := by
    have hm := bounded_readout_mono ((1 - j) * r) hi
      (mul_nonneg (by linarith) hr) (by nlinarith only [h])
    have hd := bounded_readout_loss r j hr hj.1 hj.2
    linarith only [hm, hd]
  have hl₁' := lower r₁ j₁x hj₁x hl₁
  have hl₂' := lower r₂ j₂x hj₂x hl₂
  have hu₁' := upper r₁ j₁y hr₁ hj₁y hu₁
  have hu₂' := upper r₂ j₂y hr₂ hj₂y hu₂
  -- Either sign of the difference is bounded by the same ray gap and four losses.
  apply abs_le.mpr
  constructor <;> linarith only [hl₁', hl₂', hu₁', hu₂', hj₁x.1, hj₁y.1, hj₂x.1, hj₂y.1]

/-- The two projections from a common environment and two independent paths
preserve the single-path product law, by `MeasurePreserving.prod`. -/
theorem brownian_shared_noise_marginals
    {Ω B : Type*} [MeasurableSpace Ω] [MeasurableSpace B]
    (P : MeasureTheory.Measure Ω) (BM : MeasureTheory.Measure B)
    [MeasureTheory.IsProbabilityMeasure P] [MeasureTheory.IsProbabilityMeasure BM] :
    MeasureTheory.MeasurePreserving (fun p : Ω × (B × B) => (p.1, p.2.1))
      (P.prod (BM.prod BM)) (P.prod BM) ∧
    MeasureTheory.MeasurePreserving (fun p : Ω × (B × B) => (p.1, p.2.2))
      (P.prod (BM.prod BM)) (P.prod BM) := by
  -- Retain the environment and project the first or second Brownian coordinate.
  constructor
  · exact (MeasureTheory.MeasurePreserving.id P).prod
      (MeasureTheory.measurePreserving_fst (μ := BM) (ν := BM))
  · exact (MeasureTheory.MeasurePreserving.id P).prod
      (MeasureTheory.measurePreserving_snd (μ := BM) (ν := BM))

/-- Both shared-noise projections inherit any single-path almost-sure event,
by `MeasureTheory.QuasiMeasurePreserving.ae` and `brownian_shared_noise_marginals`. -/
theorem brownian_shared_noise_event
    {Ω B : Type*} [MeasurableSpace Ω] [MeasurableSpace B]
    (P : MeasureTheory.Measure Ω) (BM : MeasureTheory.Measure B)
    [MeasureTheory.IsProbabilityMeasure P] [MeasureTheory.IsProbabilityMeasure BM]
    {A : Ω × B → Prop} (hA : ∀ᵐ p ∂P.prod BM, A p) :
    ∀ᵐ p ∂P.prod (BM.prod BM), A (p.1, p.2.1) ∧ A (p.1, p.2.2) := by
  -- The same full event is pulled back along each measure-preserving marginal.
  have hm := brownian_shared_noise_marginals P BM
  exact (hm.1.quasiMeasurePreserving.ae hA).and (hm.2.quasiMeasurePreserving.ae hA)

/-- Bounded almost-surely vanishing exterior fractions have integrable terms and
vanishing expectations, by `MeasureTheory.tendsto_integral_of_dominated_convergence`. -/
theorem brownian_shared_noise_bounded_expectation_tendsto
    {Ω : Type*} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure P] (f : ℕ → Ω → ℝ)
    (hfm : ∀ n, Measurable (f n))
    (hbound : ∀ n, ∀ᵐ ω ∂P, 0 ≤ f n ω ∧ f n ω ≤ 1)
    (hlim : ∀ᵐ ω ∂P, Filter.Tendsto (fun n => f n ω) Filter.atTop (nhds 0)) :
    (∀ n, MeasureTheory.Integrable (f n) P) ∧
      Filter.Tendsto (fun n => ∫ ω, f n ω ∂P) Filter.atTop (nhds 0) := by
  -- Each physical fraction is dominated by the integrable constant one.
  have hn (n : ℕ) : ∀ᵐ ω ∂P, ‖f n ω‖ ≤ (1 : ℝ) := by
    filter_upwards [hbound n] with ω hω
    simpa only [Real.norm_eq_abs, abs_of_nonneg hω.1] using hω.2
  have hi (n : ℕ) : MeasureTheory.Integrable (f n) P :=
    MeasureTheory.Integrable.of_bound (hfm n).aestronglyMeasurable 1 (hn n)
  refine ⟨hi, ?_⟩
  -- Dominated convergence takes the sample limit before the width limit.
  simpa only [MeasureTheory.integral_zero] using
    (MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
      (fun n => (hfm n).aestronglyMeasurable) (MeasureTheory.integrable_const 1) hn hlim)

/-- Joint Green evaluation and the measurable solution give a measurable
physical exterior fraction, using `brownian_exit_partition_certificates` for its
physical numerator and denominator. -/
theorem brownian_shared_noise_exterior_measurable
    {Ω : Type*} [MeasurableSpace Ω]
    (Z : GreensCDRP.NormalizedGreenField Ω) (hZ : Measurable Z)
    (U : BrownianStartSample Ω → BrownianStartSolution) (hU : Measurable U)
    (S t x a : ℝ) (hst : S < t) (A : Set ℝ)
    (μ : MeasureTheory.Measure (BrownianStartSample Ω))
    (hsol : ∀ᵐ p ∂μ, is_brownian_start_solution (Z p.1) p.2 a S (U p)) :
    (∀ᵐ p ∂μ, MeasureTheory.IntegrableOn (fun w =>
      AppendixC.green (Z p.1) S w t x hst * Real.exp (p.2 w + a * w)) A) ∧
    Measurable (fun p : BrownianStartSample Ω =>
      (∫ w in A, AppendixC.green (Z p.1) S w t x hst *
        Real.exp (p.2 w + a * w)) / brownianStartValue S (U p) t hst.le x) := by
  -- Joint evaluation gives a measurable integrand on sample and source point.
  let : LocallyCompactSpace ↥GreensCDRP.timeOrderedQuadruples :=
    (show IsClosed GreensCDRP.timeOrderedQuadruples from isClosed_le continuous_fst
      (continuous_fst.comp (continuous_snd.comp continuous_snd))).locallyCompactSpace
  have hg : Measurable (fun v : BrownianStartSample Ω × ℝ =>
      AppendixC.green (Z v.1.1) S v.2 t x hst) := by
    change Measurable (fun v : BrownianStartSample Ω × ℝ =>
      GreensCDRP.heat (t - S) (x - v.2) * Z v.1.1 (⟨(S, v.2, t, x), hst.le⟩, 1))
    have hz : Measurable (fun v : BrownianStartSample Ω × ℝ =>
        Z v.1.1 (⟨(S, v.2, t, x), hst.le⟩, 1)) :=
      continuous_eval.measurable.comp
        ((hZ.comp (measurable_fst.comp measurable_fst)).prodMk (by fun_prop))
    exact (GreensCDRP.measurable_heat.comp (show Measurable (fun v : BrownianStartSample Ω × ℝ => (t - S, x - v.2)) from by fun_prop)).mul hz
  have hf : Measurable (fun v : BrownianStartSample Ω × ℝ =>
      AppendixC.green (Z v.1.1) S v.2 t x hst *
        Real.exp (v.1.2 v.2 + a * v.2)) := by
    exact hg.mul (((continuous_eval.measurable.comp
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd)).add
        (measurable_snd.const_mul a)).exp)
  -- Integrate against the restricted measure, then divide by the actual value.
  have hn : Measurable (fun p : BrownianStartSample Ω =>
      ∫ w in A, AppendixC.green (Z p.1) S w t x hst * Real.exp (p.2 w + a * w)) :=
    hf.stronglyMeasurable.integral_prod_right'.measurable
  have hv : Measurable (fun p : BrownianStartSample Ω =>
      brownianStartValue S (U p) t hst.le x) := by
    exact (ContinuousMap.measurable_eval _).comp (measurable_subtype_coe.comp hU)
  refine ⟨?_, hn.div hv⟩
  -- Physical solutions certify integrability on every exterior set.
  filter_upwards [hsol] with p hp
  exact (brownian_exit_partition_certificates (Z p.1) p.2 a S t x hst (U p) hp).1.integrableOn

/-- The physical exterior fraction lies in `[0,1]` by
`brownian_exit_partition_certificates` and nonnegativity of the Green kernel. -/
theorem brownian_shared_noise_exterior_bounds
    (z : GreensCDRP.NormalizedGreenFunction)
    (hz : GreensCDRP.HasStrictlyTotallyPositiveGreenFunction z)
    (B : C(ℝ, ℝ)) (S t x a : ℝ) (hst : S < t) (A : Set ℝ)
    (u : BrownianStartSolution) (hu : is_brownian_start_solution z B a S u) :
    let f := fun w => AppendixC.green z S w t x hst * Real.exp (B w + a * w)
    let H := brownianStartValue S u t hst.le x
    MeasureTheory.IntegrableOn f A ∧
    0 ≤ (∫ w in A, f w) / H ∧ (∫ w in A, f w) / H ≤ 1 := by
  dsimp only
  -- The partition certificate identifies the positive value with the full integral.
  have hc := brownian_exit_partition_certificates z B a S t x hst u hu
  have hf (w : ℝ) : 0 ≤ AppendixC.green z S w t x hst * Real.exp (B w + a * w) :=
    (mul_pos (brownian_exit_green_pos z hz S t x w hst) (Real.exp_pos _)).le
  refine ⟨hc.1.integrableOn, ?_, ?_⟩
  · exact div_nonneg (MeasureTheory.integral_nonneg hf) hc.2.1.le
  · apply (div_le_one hc.2.1).2
    rw [hc.2.2]
    exact MeasureTheory.setIntegral_le_integral hc.1 (Filter.Eventually.of_forall hf)

/-- At strictly ordered cuts, the exterior integral is the sum of the two
closed-tail integrals, using the partition in `brownian_start_ratio_exit_bracket`. -/
theorem brownian_shared_noise_exterior_eq_tails
    (f : ℝ → ℝ) (hf : MeasureTheory.Integrable f) (lo hi : ℝ) (hband : lo < hi) :
    MeasureTheory.IntegrableOn f (Set.Iic lo) ∧
    MeasureTheory.IntegrableOn f (Set.Ici hi) ∧
    (∫ w in (Set.Ioo lo hi)ᶜ, f w) =
      (∫ w in Set.Iic lo, f w) + ∫ w in Set.Ici hi, f w := by
  -- The complementary band is the disjoint union of the two closed tails.
  have heq : (Set.Ioo lo hi)ᶜ = Set.Iic lo ∪ Set.Ici hi := by
    ext w
    simp only [Set.mem_compl_iff, Set.mem_Ioo, not_and_or, not_lt, Set.mem_union,
      Set.mem_Iic, Set.mem_Ici]
  have hdis : Disjoint (Set.Iic lo) (Set.Ici hi) := by
    rw [Set.disjoint_left]
    intro w hwlo hwhi
    exact (not_le_of_gt hband) (hwhi.trans hwlo)
  refine ⟨hf.integrableOn, hf.integrableOn, ?_⟩
  rw [heq, MeasureTheory.setIntegral_union hdis measurableSet_Ici
    hf.integrableOn hf.integrableOn]

/-- The two physical Brownian-start ratios satisfy the bounded shared-ray
bracket, by `brownian_start_ratio_exit_bracket` for each path. -/
theorem brownian_shared_noise_physical_bracket
    (z : GreensCDRP.NormalizedGreenFunction)
    (hz : GreensCDRP.HasStrictlyTotallyPositiveGreenFunction z)
    (B₁ B₂ : C(ℝ, ℝ)) (S t x y a lo hi : ℝ)
    (hst : S < t) (hxy : x ≤ y) (hband : lo < hi)
    (u₁ u₂ : BrownianStartSolution)
    (hu₁ : is_brownian_start_solution z B₁ a S u₁)
    (hu₂ : is_brownian_start_solution z B₂ a S u₂) :
    let H := fun (u : BrownianStartSolution) p => brownianStartValue S u t hst.le p
    let Q := fun v => AppendixC.green z S v t y hst / AppendixC.green z S v t x hst
    let J := fun (B : C(ℝ, ℝ)) (u : BrownianStartSolution) p =>
      (∫ w in (Set.Ioo lo hi)ᶜ,
        AppendixC.green z S w t p hst * Real.exp (B w + a * w)) / H u p
    let r₁ := H u₁ y / H u₁ x
    let r₂ := H u₂ y / H u₂ x
    MeasureTheory.IntegrableOn (fun w => AppendixC.green z S w t x hst * Real.exp (B₁ w + a * w)) (Set.Ioo lo hi)ᶜ ∧
    MeasureTheory.IntegrableOn (fun w => AppendixC.green z S w t y hst * Real.exp (B₁ w + a * w)) (Set.Ioo lo hi)ᶜ ∧
    MeasureTheory.IntegrableOn (fun w => AppendixC.green z S w t x hst * Real.exp (B₂ w + a * w)) (Set.Ioo lo hi)ᶜ ∧
    MeasureTheory.IntegrableOn (fun w => AppendixC.green z S w t y hst * Real.exp (B₂ w + a * w)) (Set.Ioo lo hi)ᶜ ∧
    |r₁ / (1 + r₁) - r₂ / (1 + r₂)| ≤
      (Q hi / (1 + Q hi) - Q lo / (1 + Q lo)) +
        J B₁ u₁ x + J B₁ u₁ y + J B₂ u₂ x + J B₂ u₂ y := by
  dsimp only
  -- The two brackets have identical Green rays and their own physical integrals.
  have hb₁ := brownian_start_ratio_exit_bracket z hz B₁ S t x y a lo hi hst hxy hband u₁ hu₁
  have hb₂ := brownian_start_ratio_exit_bracket z hz B₂ S t x y a lo hi hst hxy hband u₂ hu₂
  have hj₁x := brownian_shared_noise_exterior_bounds z hz B₁ S t x a hst (Set.Ioo lo hi)ᶜ u₁ hu₁
  have hj₁y := brownian_shared_noise_exterior_bounds z hz B₁ S t y a hst (Set.Ioo lo hi)ᶜ u₁ hu₁
  have hj₂x := brownian_shared_noise_exterior_bounds z hz B₂ S t x a hst (Set.Ioo lo hi)ᶜ u₂ hu₂
  have hj₂y := brownian_shared_noise_exterior_bounds z hz B₂ S t y a hst (Set.Ioo lo hi)ᶜ u₂ hu₂
  -- Positivity of physical values and kernels allows the bounded conversion.
  have hq : 0 ≤ AppendixC.green z S lo t y hst / AppendixC.green z S lo t x hst :=
    (div_pos (brownian_exit_green_pos z hz S t y lo hst)
      (brownian_exit_green_pos z hz S t x lo hst)).le
  have hr₁ : 0 ≤ brownianStartValue S u₁ t hst.le y / brownianStartValue S u₁ t hst.le x :=
    (div_pos (hb₁.1 y).2.1 (hb₁.1 x).2.1).le
  have hr₂ : 0 ≤ brownianStartValue S u₂ t hst.le y / brownianStartValue S u₂ t hst.le x :=
    (div_pos (hb₂.1 y).2.1 (hb₂.1 x).2.1).le
  refine ⟨hj₁x.1, hj₁y.1, hj₂x.1, hj₂y.1, ?_⟩
  exact brownian_shared_noise_bounded_bracket _ _ _ _ _ _ _ _ hq hr₁ hr₂
    hj₁x.2 hj₁y.2 hj₂x.2 hj₂y.2 hb₁.2.2.1 hb₁.2.2.2 hb₂.2.2.1 hb₂.2.2.2

/-- The expectation bound in `brownian_ray_bounded_gap` is unchanged when
both independent Brownian paths are adjoined to the common environment. -/
theorem brownian_shared_noise_ray_gap
    (ι : HermiteSobolev.Inclusion) (U : HermiteSobolev.L2Actions)
    (R : HermiteSobolev.TestActions ι U) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (BM : MeasureTheory.Measure C(ℝ, ℝ)) [MeasureTheory.IsProbabilityMeasure BM]
    (u α β x y : ℝ) (hu : 0 < u) (hab : α ≤ β) (hxy : x ≤ y) :
    let Q := fun (l : ℝ) (ω : HermiteSobolev.HDual) => AppendixC.green (Z ω) (-u) (l * u) 0 y (by linarith only [hu]) /
      AppendixC.green (Z ω) (-u) (l * u) 0 x (by linarith only [hu])
    let F := fun (ω : HermiteSobolev.HDual) => Q β ω / (1 + Q β ω) - Q α ω / (1 + Q α ω)
    (∀ᵐ p : HermiteSobolev.HDual × (C(ℝ, ℝ) × C(ℝ, ℝ)) ∂P.1.prod (BM.prod BM), 0 ≤ F p.1) ∧
    MeasureTheory.Integrable (fun p : HermiteSobolev.HDual × (C(ℝ, ℝ) × C(ℝ, ℝ)) => F p.1) (P.1.prod (BM.prod BM)) ∧
    (∫ p : HermiteSobolev.HDual × (C(ℝ, ℝ) × C(ℝ, ℝ)), F p.1 ∂P.1.prod (BM.prod BM)) ≤ Real.exp ((β - α) * (y - x)) - 1 := by
  let : MeasureTheory.IsProbabilityMeasure P.1 := P.property.1
  -- The ray gap depends only on the environment and has the accepted bound.
  have hg := brownian_ray_bounded_gap ι U R P W hW hrecall Z hZ u α β x y hu hab hxy
  let Q := fun (l : ℝ) (ω : HermiteSobolev.HDual) => AppendixC.green (Z ω) (-u) (l * u) 0 y (by linarith only [hu]) /
    AppendixC.green (Z ω) (-u) (l * u) 0 x (by linarith only [hu])
  let F := fun (ω : HermiteSobolev.HDual) => Q β ω / (1 + Q β ω) - Q α ω / (1 + Q α ω)
  change (∀ᵐ p : HermiteSobolev.HDual × (C(ℝ, ℝ) × C(ℝ, ℝ)) ∂P.1.prod (BM.prod BM), 0 ≤ F p.1) ∧
    MeasureTheory.Integrable (fun p : HermiteSobolev.HDual × (C(ℝ, ℝ) × C(ℝ, ℝ)) => F p.1) (P.1.prod (BM.prod BM)) ∧
    (∫ p : HermiteSobolev.HDual × (C(ℝ, ℝ) × C(ℝ, ℝ)), F p.1 ∂P.1.prod (BM.prod BM)) ≤ Real.exp ((β - α) * (y - x)) - 1
  change (∀ᵐ ω ∂P.1, 0 ≤ F ω) ∧ MeasureTheory.Integrable F P.1 ∧
    (∫ ω, F ω ∂P.1) ≤ Real.exp ((β - α) * (y - x)) - 1 at hg
  have hp := MeasureTheory.measurePreserving_fst (μ := P.1) (ν := BM.prod BM)
  refine ⟨hp.quasiMeasurePreserving.ae hg.1, ?_, ?_⟩
  · exact hp.integrable_comp_of_integrable hg.2.1
  -- The first marginal transports the integral, preserving the uniform constant.
  · have hm : MeasureTheory.AEStronglyMeasurable F (MeasureTheory.Measure.map Prod.fst (P.1.prod (BM.prod BM))) := by
      rw [hp.map_eq]
      exact hg.2.1.aestronglyMeasurable
    have he := MeasureTheory.integral_map hp.measurable.aemeasurable hm
    rw [hp.map_eq] at he
    exact he.symm.le.trans hg.2.2

/-- The positive deterministic suffix of a strictly increasing subsequence
preserves its order, as used by `exists_stationary_rational_exit_subsequence`. -/
theorem brownian_shared_noise_positive_suffix (u : ℕ → ℕ) (hu : StrictMono u) :
    StrictMono (fun k => u (k + 1)) ∧ ∀ k, 0 < u (k + 1) := by
  -- Strict increase makes the first retained index positive and preserves order.
  refine ⟨fun _ _ h => hu (Nat.add_lt_add_right h 1), ?_⟩
  intro k
  exact lt_of_le_of_lt (Nat.zero_le _) (hu (Nat.zero_lt_succ k))

/-- The common family and positive suffix from
`exists_stationary_rational_exit_subsequence` have vanishing physical exterior
expectations at time zero. The cuts use exactly the positive duration. -/
theorem exists_stationary_zero_exterior_expectation
    (ι : HermiteSobolev.Inclusion) (U : HermiteSobolev.L2Actions)
    (R : HermiteSobolev.TestActions ι U) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (BM : MeasureTheory.Measure C(ℝ, ℝ)) [MeasureTheory.IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0) :
    ∃ (V : BrownianStartFamily HermiteSobolev.HDual) (u : ℕ → ℕ)
      (hu : ∀ k, 0 < u k) (E : Set (BrownianStartSample HermiteSobolev.HDual)),
      Measurable (fun q : (ℝ × ℝ) × BrownianStartSample HermiteSobolev.HDual => V q.1 q.2) ∧
      (∀ S lam : ℝ, ∀ᵐ p ∂P.1.prod BM,
        is_brownian_start_solution (Z p.1) p.2 lam S (V (S, lam) p)) ∧
      StrictMono u ∧ MeasurableSet E ∧ P.1.prod BM E = 1 ∧
      (∀ p ∈ E, ∀ (n : ℕ) (lam : ℚ),
        is_brownian_start_solution (Z p.1) p.2 (lam : ℝ) (-(n : ℝ))
          (V (-(n : ℝ), (lam : ℝ)) p)) ∧
      (∀ p ∈ E, GreensCDRP.HasStrictlyTotallyPositiveGreenFunction (Z p.1)) ∧
      ∀ (lam x η : ℚ), 0 < η →
        let hst : ∀ k, -(u k : ℝ) < 0 := fun k => neg_neg_of_pos (by exact_mod_cast hu k)
        let J := fun k (p : BrownianStartSample HermiteSobolev.HDual) =>
          (∫ w in (Set.Ioo (((lam : ℝ) - (η : ℝ)) * (u k : ℝ))
            (((lam : ℝ) + (η : ℝ)) * (u k : ℝ)))ᶜ,
            AppendixC.green (Z p.1) (-(u k : ℝ)) w 0 (x : ℝ) (hst k) *
              Real.exp (p.2 w + (lam : ℝ) * w)) /
            brownianStartValue (-(u k : ℝ)) (V (-(u k : ℝ), (lam : ℝ)) p)
              0 (hst k).le (x : ℝ)
        (∀ k, Measurable (J k)) ∧
        (∀ k, ∀ᵐ p ∂P.1.prod BM, MeasureTheory.Integrable (fun w =>
          AppendixC.green (Z p.1) (-(u k : ℝ)) w 0 (x : ℝ) (hst k) *
            Real.exp (p.2 w + (lam : ℝ) * w))) ∧
        (∀ k, ∀ᵐ p ∂P.1.prod BM, 0 ≤ J k p ∧ J k p ≤ 1) ∧
        (∀ᵐ p ∂P.1.prod BM, Filter.Tendsto (fun k => J k p) Filter.atTop (nhds 0)) ∧
        (∀ k, MeasureTheory.Integrable (J k) (P.1.prod BM)) ∧
        Filter.Tendsto (fun k => ∫ p, J k p ∂P.1.prod BM) Filter.atTop (nhds 0) := by
  classical
  let : MeasureTheory.IsProbabilityMeasure P.1 := P.property.1
  -- Keep the exit provider's actual family and event; discard just index zero.
  obtain ⟨V, v, E, hVm, hV, _, hv, hEm, hE, hsol, hTP, _, htail⟩ :=
    exists_stationary_rational_exit_subsequence ι U R P W hW hrecall Z hZ BM hBM
  have hs := brownian_shared_noise_positive_suffix v hv
  refine ⟨V, (fun k => v (k + 1)), hs.2, E, hVm, hV, hs.1, hEm, hE, hsol, hTP, ?_⟩
  intro lam x η hη
  dsimp only
  let u := fun k => v (k + 1)
  have hst (k : ℕ) : -(u k : ℝ) < 0 := neg_neg_of_pos (by exact_mod_cast hs.2 k)
  let J := fun k (p : BrownianStartSample HermiteSobolev.HDual) =>
    (∫ w in (Set.Ioo (((lam : ℝ) - (η : ℝ)) * (u k : ℝ))
      (((lam : ℝ) + (η : ℝ)) * (u k : ℝ)))ᶜ,
      AppendixC.green (Z p.1) (-(u k : ℝ)) w 0 (x : ℝ) (hst k) *
        Real.exp (p.2 w + (lam : ℝ) * w)) /
      brownianStartValue (-(u k : ℝ)) (V (-(u k : ℝ), (lam : ℝ)) p)
        0 (hst k).le (x : ℝ)
  change (∀ k, Measurable (J k)) ∧ _
  have he : ∀ᵐ p ∂P.1.prod BM, p ∈ E := by
    apply MeasureTheory.ae_iff.mpr
    change P.1.prod BM Eᶜ = 0
    rw [MeasureTheory.measure_compl hEm (MeasureTheory.measure_ne_top _ E), hE,
      MeasureTheory.measure_univ]
    simp only [tsub_self]
  -- Joint measurability applies to the same physical solution at each source.
  have hm (k : ℕ) : Measurable (J k) := by
    exact (brownian_shared_noise_exterior_measurable Z hZ.1 _
      (hVm.comp (measurable_const.prodMk measurable_id)) _ _ _ _ (hst k) _
      (P.1.prod BM) (hV (-(u k : ℝ)) lam)).2
  have hi (k : ℕ) : ∀ᵐ p ∂P.1.prod BM, MeasureTheory.Integrable (fun w =>
      AppendixC.green (Z p.1) (-(u k : ℝ)) w 0 (x : ℝ) (hst k) *
        Real.exp (p.2 w + (lam : ℝ) * w)) := by
    -- Full physical integrability also certifies the restricted exterior integral.
    filter_upwards [he] with p hp
    exact (brownian_exit_partition_certificates (Z p.1) p.2 (lam : ℝ)
      (-(u k : ℝ)) 0 x (hst k) _ (hsol p hp (u k) lam)).1
  have hb (k : ℕ) : ∀ᵐ p ∂P.1.prod BM, 0 ≤ J k p ∧ J k p ≤ 1 := by
    filter_upwards [he] with p hp
    exact brownian_shared_noise_exterior_bounds (Z p.1) (hTP p hp) p.2
      (-(u k : ℝ)) 0 x lam (hst k) _ _ (hsol p hp (u k) lam) |>.2
  have hl : ∀ᵐ p ∂P.1.prod BM,
      Filter.Tendsto (fun k => J k p) Filter.atTop (nhds 0) := by
    filter_upwards [he] with p hp
    have ht := htail p hp lam 0 x η hη
    -- At terminal time zero the duration is u k, for either sign of lam.
    have hr := ht.2.1.comp (Filter.tendsto_add_atTop_nat 1)
    have hl := ht.2.2.comp (Filter.tendsto_add_atTop_nat 1)
    have hsum := hl.add hr
    simp only [add_zero] at hsum
    apply hsum.congr'
    apply Filter.Eventually.of_forall
    intro k
    have hc := brownian_exit_partition_certificates (Z p.1) p.2 (lam : ℝ)
      (-(u k : ℝ)) 0 x (hst k) _ (hsol p hp (u k) lam)
    have hband : ((lam : ℝ) - η) * (u k : ℝ) < ((lam : ℝ) + η) * (u k : ℝ) := by
      have hη' : (0 : ℝ) < η := by exact_mod_cast hη
      have hu' : (0 : ℝ) < u k := by exact_mod_cast hs.2 k
      nlinarith only [mul_pos hη' hu']
    -- Disjoint closed tails partition the exterior; cancel their common value.
    have hsplit := brownian_shared_noise_exterior_eq_tails _ hc.1 _ _ hband
    dsimp only [Function.comp_def] at *
    simp only [Rat.cast_zero, sub_neg_eq_add, zero_add, u, hst k, dite_eq_left] at *
    symm
    dsimp only [J]
    rw [hsplit.2.2, add_div]
  -- First take the sequence limit at this fixed positive rational width.
  exact ⟨hm, hi, hb, hl, brownian_shared_noise_bounded_expectation_tendsto
    (P.1.prod BM) J hm hb hl⟩

/-- Both independent path copies of a bounded exterior fraction have vanishing
expectations, by `brownian_shared_noise_marginals` and
`brownian_shared_noise_bounded_expectation_tendsto` and
`MeasureTheory.tendsto_integral_of_dominated_convergence`. -/
theorem brownian_shared_noise_copy_expectations
    {Ω B : Type*} [MeasurableSpace Ω] [MeasurableSpace B]
    (P : MeasureTheory.Measure Ω) (BM : MeasureTheory.Measure B)
    [MeasureTheory.IsProbabilityMeasure P] [MeasureTheory.IsProbabilityMeasure BM]
    (f : ℕ → Ω × B → ℝ) (hm : ∀ k, Measurable (f k))
    (hb : ∀ k, ∀ᵐ p ∂P.prod BM, 0 ≤ f k p ∧ f k p ≤ 1)
    (hl : ∀ᵐ p ∂P.prod BM, Filter.Tendsto (fun k => f k p) Filter.atTop (nhds 0)) :
    (∀ k, MeasureTheory.Integrable (fun p : Ω × (B × B) => f k (p.1, p.2.1))
      (P.prod (BM.prod BM))) ∧
    Filter.Tendsto (fun k => ∫ p : Ω × (B × B), f k (p.1, p.2.1)
      ∂P.prod (BM.prod BM)) Filter.atTop (nhds 0) ∧
    (∀ k, MeasureTheory.Integrable (fun p : Ω × (B × B) => f k (p.1, p.2.2))
      (P.prod (BM.prod BM))) ∧
    Filter.Tendsto (fun k => ∫ p : Ω × (B × B), f k (p.1, p.2.2)
      ∂P.prod (BM.prod BM)) Filter.atTop (nhds 0) := by
  -- Each projection preserves the very same single-path law and full event.
  have hπ := brownian_shared_noise_marginals P BM
  have h₁ := brownian_shared_noise_bounded_expectation_tendsto (P.prod (BM.prod BM))
    (fun k p => f k (p.1, p.2.1)) (fun k => (hm k).comp hπ.1.measurable)
    (fun k => hπ.1.quasiMeasurePreserving.ae (hb k)) (hπ.1.quasiMeasurePreserving.ae hl)
  have h₂ := brownian_shared_noise_bounded_expectation_tendsto (P.prod (BM.prod BM))
    (fun k p => f k (p.1, p.2.2)) (fun k => (hm k).comp hπ.2.measurable)
    (fun k => hπ.2.quasiMeasurePreserving.ae (hb k)) (hπ.2.quasiMeasurePreserving.ae hl)
  -- Dominated convergence is taken separately for each copy at fixed width.
  exact ⟨h₁.1, h₁.2, h₂.1, h₂.2⟩

/-- Continuity of the exponential gives the arbitrarily small positive rational
width needed in the bound of `brownian_shared_noise_ray_gap`, by
`exists_rat_btwn` and `Continuous.continuousAt`. -/
theorem brownian_shared_noise_small_rational_width (d ε : ℝ) (hε : 0 < ε) :
    ∃ η : ℚ, 0 < η ∧ Real.exp (2 * (η : ℝ) * d) - 1 < ε := by
  -- First choose a real neighborhood where the ray-gap bound is small.
  have hc : Continuous (fun z : ℝ => Real.exp (2 * z * d) - 1) := by fun_prop
  have he : ∀ᶠ z : ℝ in nhds 0, Real.exp (2 * z * d) - 1 < ε := by
    apply hc.continuousAt.eventually_lt continuousAt_const
    simpa using hε
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp he
  -- Rational density supplies a positive width in that same neighborhood.
  obtain ⟨η, hη, hηδ⟩ := exists_rat_btwn hδ
  refine ⟨η, by exact_mod_cast hη, ?_⟩
  apply hball
  simp only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hη]
  exact hηδ

/-- The two Brownian starts in one environment have asymptotically identical
bounded ratio readouts, using `exists_stationary_zero_exterior_expectation`
and `brownian_shared_noise_physical_bracket`; the accepted inputs are
`exists_stationary_rational_exit_subsequence` and `brownian_ray_bounded_gap`. -/
theorem exists_brownian_shared_noise_ratio_coupling
    (ι : HermiteSobolev.Inclusion) (U : HermiteSobolev.L2Actions)
    (R : HermiteSobolev.TestActions ι U) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (BM : MeasureTheory.Measure C(ℝ, ℝ)) [MeasureTheory.IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0) :
    ∃ (V : BrownianStartFamily HermiteSobolev.HDual) (u : ℕ → ℕ)
      (hu : ∀ k, 0 < u k),
      Measurable (fun q : (ℝ × ℝ) × BrownianStartSample HermiteSobolev.HDual => V q.1 q.2) ∧
      (∀ S lam : ℝ, ∀ᵐ p ∂P.1.prod BM,
        is_brownian_start_solution (Z p.1) p.2 lam S (V (S, lam) p)) ∧
      StrictMono u ∧ ∀ (lam x y : ℚ), x ≤ y →
        let hst : ∀ k, -(u k : ℝ) < 0 := fun k => neg_neg_of_pos (by exact_mod_cast hu k)
        let H := fun k (p : BrownianStartSample HermiteSobolev.HDual) z =>
          brownianStartValue (-(u k : ℝ)) (V (-(u k : ℝ), (lam : ℝ)) p) 0 (hst k).le z
        let r := fun k p => H k p (y : ℝ) / H k p (x : ℝ)
        let D := fun k (p : HermiteSobolev.HDual × (C(ℝ, ℝ) × C(ℝ, ℝ))) =>
          |r k (p.1, p.2.1) / (1 + r k (p.1, p.2.1)) -
            r k (p.1, p.2.2) / (1 + r k (p.1, p.2.2))|
        (∀ k, MeasureTheory.Integrable (D k) (P.1.prod (BM.prod BM))) ∧
        Filter.Tendsto (fun k => ∫ p, D k p ∂P.1.prod (BM.prod BM)) Filter.atTop (nhds 0) := by
  let : MeasureTheory.IsProbabilityMeasure P.1 := P.property.1
  obtain ⟨V, u, hu, E, hVm, hV, hmono, hEm, hE, hsol, hTP, hj⟩ :=
    exists_stationary_zero_exterior_expectation ι U R P W hW hrecall Z hZ BM hBM
  refine ⟨V, u, hu, hVm, hV, hmono, ?_⟩
  intro lam x y hxy
  dsimp only
  let μ := P.1.prod (BM.prod BM)
  let π₁ := fun p : HermiteSobolev.HDual × (C(ℝ, ℝ) × C(ℝ, ℝ)) => (p.1, p.2.1)
  let π₂ := fun p : HermiteSobolev.HDual × (C(ℝ, ℝ) × C(ℝ, ℝ)) => (p.1, p.2.2)
  have hst (k : ℕ) : -(u k : ℝ) < 0 := neg_neg_of_pos (by exact_mod_cast hu k)
  let H := fun k (p : BrownianStartSample HermiteSobolev.HDual) z =>
    brownianStartValue (-(u k : ℝ)) (V (-(u k : ℝ), (lam : ℝ)) p) 0 (hst k).le z
  let r := fun k p => H k p (y : ℝ) / H k p (x : ℝ)
  let D := fun k p => |r k (π₁ p) / (1 + r k (π₁ p)) - r k (π₂ p) / (1 + r k (π₂ p))|
  change (∀ k, MeasureTheory.Integrable (D k) μ) ∧ _
  -- Pull the original common physical event through both product marginals.
  have he : ∀ᵐ p ∂P.1.prod BM, p ∈ E := by
    apply MeasureTheory.ae_iff.mpr
    change P.1.prod BM Eᶜ = 0
    rw [MeasureTheory.measure_compl hEm (MeasureTheory.measure_ne_top _ E), hE,
      MeasureTheory.measure_univ]
    simp only [tsub_self]
  have he₂ := brownian_shared_noise_event P.1 BM he
  -- Borel value evaluation makes both projected readouts measurable.
  have hHm (k : ℕ) (z : ℝ) : Measurable (fun p => H k p z) :=
    (ContinuousMap.measurable_eval _).comp
      (measurable_subtype_coe.comp (hVm.comp (measurable_const.prodMk measurable_id)))
  have hrm (k : ℕ) : Measurable (r k) := (hHm k y).div (hHm k x)
  have hDm (k : ℕ) : Measurable (D k) := by
    -- Compose with each Brownian projection and apply the bounded readout.
    have h₁ := (hrm k).comp (show Measurable π₁ from by fun_prop)
    have h₂ := (hrm k).comp (show Measurable π₂ from by fun_prop)
    exact ((h₁.div (measurable_const.add h₁)).sub
      (h₂.div (measurable_const.add h₂))).abs
  have hi (k : ℕ) : MeasureTheory.Integrable (D k) μ := by
    -- Positive physical ratios put each readout in [0,1], uniformly in k.
    apply MeasureTheory.Integrable.of_bound (hDm k).aestronglyMeasurable 2
    filter_upwards [he₂] with p hp
    have hb (q : BrownianStartSample HermiteSobolev.HDual) (hq : q ∈ E) :
        0 ≤ r k q / (1 + r k q) ∧ r k q / (1 + r k q) ≤ 1 := by
      -- The physical partition certifies positive numerator and denominator.
      have hc z := brownian_exit_partition_certificates (Z q.1) q.2 (lam : ℝ)
        (-(u k : ℝ)) 0 z (hst k) _ (hsol q hq (u k) lam)
      have hr : 0 ≤ r k q := (div_pos (hc y).2.1 (hc x).2.1).le
      exact ⟨div_nonneg hr (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩
    have h₁ := hb (π₁ p) hp.1
    have h₂ := hb (π₂ p) hp.2
    rw [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)]
    exact abs_le.mpr ⟨by linarith only [h₁.1, h₂.2], by linarith only [h₁.2, h₂.1]⟩
  refine ⟨hi, tendsto_order.mpr ⟨?_, ?_⟩⟩
  · intro b hb
    -- Nonnegativity supplies every lower neighborhood inequality.
    exact Filter.Eventually.of_forall fun k => hb.trans_le (MeasureTheory.integral_nonneg fun _ => abs_nonneg _)
  · intro ε hε
    -- Choose the width first; only then take the common subsequence limit.
    obtain ⟨η, hη, hsmall⟩ := brownian_shared_noise_small_rational_width ((y : ℝ) - x) (ε / 2) (by linarith)
    let J := fun (z : ℚ) k (p : BrownianStartSample HermiteSobolev.HDual) =>
      (∫ w in (Set.Ioo (((lam : ℝ) - η) * (u k : ℝ)) (((lam : ℝ) + η) * (u k : ℝ)))ᶜ,
        AppendixC.green (Z p.1) (-(u k : ℝ)) w 0 z (hst k) * Real.exp (p.2 w + (lam : ℝ) * w)) / H k p z
    have hc z := hj lam z η hη
    have hx := brownian_shared_noise_copy_expectations P.1 BM (J x) (hc x).1 (hc x).2.2.1 (hc x).2.2.2.1
    have hy := brownian_shared_noise_copy_expectations P.1 BM (J y) (hc y).1 (hc y).2.2.1 (hc y).2.2.2.1
    have hsum := ((hx.2.1.add hy.2.1).add hx.2.2.2).add hy.2.2.2
    simp only [add_zero] at hsum
    filter_upwards [(tendsto_order.mp hsum).2 (ε / 2) (by linarith)] with k hk
    have huk : (0 : ℝ) < u k := by exact_mod_cast hu k
    have hg := brownian_shared_noise_ray_gap ι U R P W hW hrecall Z hZ BM (u k)
      ((lam : ℝ) - η) ((lam : ℝ) + η) x y huk (by exact_mod_cast (show lam - η ≤ lam + η by linarith)) (by exact_mod_cast hxy)
    -- Integrate the physical bracket and split its five integrable terms.
    have hb := MeasureTheory.integral_mono_ae (hi k)
      ((((hg.2.1.add (hx.1 k)).add (hy.1 k)).add (hx.2.2.1 k)).add (hy.2.2.1 k)) (show ∀ᵐ p ∂μ, D k p ≤ _ from by
        filter_upwards [he₂] with p hp
        exact (brownian_shared_noise_physical_bracket (Z p.1) (hTP (π₁ p) hp.1) p.2.1 p.2.2
          (-(u k : ℝ)) 0 x y lam _ _ (hst k) (by exact_mod_cast hxy)
          (by
            have hηr : (0 : ℝ) < η := by exact_mod_cast hη
            nlinarith only [mul_pos hηr huk])
          _ _ (hsol (π₁ p) hp.1 (u k) lam) (hsol (π₂ p) hp.2 (u k) lam)).2.2.2.2)
    have hadd := MeasureTheory.integral_add (((hg.2.1.add (hx.1 k)).add (hy.1 k)).add (hx.2.2.1 k)) (hy.2.2.1 k)
    have hadd₁ := MeasureTheory.integral_add ((hg.2.1.add (hx.1 k)).add (hy.1 k)) (hx.2.2.1 k)
    have hadd₂ := MeasureTheory.integral_add (hg.2.1.add (hx.1 k)) (hy.1 k)
    have hadd₃ := MeasureTheory.integral_add hg.2.1 (hx.1 k)
    dsimp only [Pi.add_apply] at hadd hadd₁ hadd₂ hadd₃
    dsimp only [μ, Pi.add_apply] at hb
    rw [hadd, hadd₁, hadd₂, hadd₃] at hb
    have hgap := hg.2.2
    have heq : ((lam : ℝ) + η - ((lam : ℝ) - η)) = 2 * (η : ℝ) := by ring
    rw [heq] at hgap
    linarith only [hb, hgap, hsmall, hk]

end KPZErgodicity
