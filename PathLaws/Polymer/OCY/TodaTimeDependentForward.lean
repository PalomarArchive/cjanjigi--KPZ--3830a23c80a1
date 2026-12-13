module

public import PathLaws.Polymer.OCY.TodaRowLinkForward
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

@[expose] public section

open MeasureTheory Set Filter
open scoped Interval NNReal Topology ContDiff

namespace PathLaws.Polymer.OCY

/-- The time-product case of the real-time normalization of
`toda_row_link_integrate_forward`: a static forward equation integrates against a
continuously differentiable time factor. The time integral is oriented from zero
and uses the nonnegative-time probability curve. -/
theorem toda_time_product_forward {E : Type*} [MeasurableSpace E]
    (μ : ℝ≥0 → Measure E) (f g : E → ℝ) (a : ℝ → ℝ) (T : ℝ≥0)
    (ha : ContDiff ℝ 1 a)
    (hf : ∀ t, Integrable f (μ t)) (hg : ∀ t, Integrable g (μ t))
    (hgi : IntervalIntegrable (fun s : ℝ => ∫ z, g z ∂μ s.toNNReal) volume 0 T)
    (hforward : ∀ t ∈ Icc (0 : ℝ) T,
      (∫ z, f z ∂μ t.toNNReal) - (∫ z, f z ∂μ 0) =
        ∫ s : ℝ in 0..t, ∫ z, g z ∂μ s.toNNReal) :
    IntervalIntegrable (fun s : ℝ => ∫ z,
      (deriv a s * f z + a s * g z) ∂μ s.toNNReal) volume 0 T ∧
    (∫ z, a T * f z ∂μ T) - (∫ z, a 0 * f z ∂μ 0) =
      ∫ s : ℝ in 0..T, ∫ z, (deriv a s * f z + a s * g z) ∂μ s.toNNReal := by
  let H : ℝ → ℝ := fun s => ∫ z, g z ∂μ s.toNNReal
  let V : ℝ → ℝ := (fun _ => (∫ z, f z ∂μ 0)) + fun t => ∫ s : ℝ in 0..t, H s
  -- The static identity identifies the expectation with its integral primitive.
  have hV (t : ℝ) (ht : t ∈ Icc 0 (T : ℝ)) : V t = ∫ z, f z ∂μ t.toNNReal := by
    dsimp [V, H]
    linarith [hforward t ht]
  -- Both factors are absolutely continuous, including on a degenerate interval.
  have haac : AbsolutelyContinuousOnInterval a 0 (T : ℝ) :=
    ha.contDiffOn.absolutelyContinuousOnInterval
  have hvac : AbsolutelyContinuousOnInterval V 0 (T : ℝ) := by
    exact (contDiff_const.contDiffOn.absolutelyContinuousOnInterval).add
      (hgi.absolutelyContinuousOnInterval_intervalIntegral (by simp))
  have hprod := haac.integral_deriv_mul_eq_sub hvac
  have hderiv : ∀ᵐ t, t ∈ uIcc (0 : ℝ) T → deriv V t = H t := by
    filter_upwards [hgi.ae_hasDerivAt_integral] with t ht htmem
    simpa only [V, H, zero_add] using
      ((hasDerivAt_const t (∫ z, f z ∂μ 0)).add (ht htmem 0 (by simp))).deriv
  have htime : IntervalIntegrable (fun t : ℝ => deriv a t * V t + a t * deriv V t)
      volume 0 T :=
    (haac.intervalIntegrable_deriv.mul_continuousOn hvac.continuousOn).add
      (hvac.intervalIntegrable_deriv.continuousOn_mul haac.continuousOn)
  have heq : ∀ᵐ t ∂volume.restrict (uIoc (0 : ℝ) T),
      deriv a t * V t + a t * deriv V t =
        ∫ z, (deriv a t * f z + a t * g z) ∂μ t.toNNReal := by
    filter_upwards [ae_restrict_mem measurableSet_uIoc, ae_restrict_of_ae hderiv] with t ht hd
    have ht' : t ∈ Icc (0 : ℝ) T := by
      rw [← uIcc_of_le (show (0 : ℝ) ≤ T from T.property)]
      exact uIoc_subset_uIcc ht
    rw [hV t ht', hd (uIoc_subset_uIcc ht)]
    rw [integral_add ((hf _).const_mul _) ((hg _).const_mul _), integral_const_mul,
      integral_const_mul]
  -- Integration by parts gives both integrability and the endpoint formula.
  refine ⟨htime.congr_ae heq, ?_⟩
  rw [integral_const_mul, integral_const_mul, ← intervalIntegral.integral_congr_ae_restrict heq]
  rw [hV T ⟨T.property, le_rfl⟩, hV 0 ⟨le_rfl, T.property⟩] at hprod
  simp only [Real.toNNReal_coe, Real.toNNReal_zero] at hprod
  exact hprod.symm

/-- Transport the integrable time expectation in `toda_row_link_integrate_forward`
from its occupation measure to the real interval, without a continuity assumption. -/
theorem toda_occupation_time_real (H : ℝ≥0 → ℝ) (q : ℝ≥0)
    (hH : Integrable (fun u : Iic q => H u.1) (occupationTimeMeasure q)) :
    IntervalIntegrable (fun s : ℝ => H s.toNNReal) volume 0 q ∧
    (∫ u : Iic q, H u.1 ∂occupationTimeMeasure q) =
      ∫ s : ℝ in 0..(q : ℝ), H s.toNNReal := by
  let e : Iic q → ℝ := fun u => (u.1 : ℝ)
  let h : ℝ → ℝ := fun s => H s.toNNReal
  -- The occupation measure maps to Lebesgue measure on the closed interval.
  have he : MeasurableEmbedding e :=
    (NNReal.isClosedEmbedding_coe.comp isClosed_Iic.isClosedEmbedding_subtypeVal).measurableEmbedding
  have hp : MeasurePreserving e (occupationTimeMeasure q)
      (volume.restrict (Icc 0 (q : ℝ))) :=
    ⟨he.measurable, OccupationExponential.map_occupationTimeMeasure q⟩
  have heval : h ∘ e = fun u : Iic q => H u.1 := by
    funext u
    simp only [Function.comp_apply, h, e, Real.toNNReal_coe]
  have hi : Integrable h (volume.restrict (Icc 0 (q : ℝ))) :=
    (hp.integrable_comp_emb he).mp (heval ▸ hH)
  refine ⟨(intervalIntegrable_iff_integrableOn_Icc_of_le q.property).2 hi, ?_⟩
  -- The endpoint has zero Lebesgue mass, so the two interval conventions agree.
  calc
    _ = ∫ u : Iic q, h (e u) ∂occupationTimeMeasure q := by rw [← heval]; rfl
    _ = ∫ s in Icc 0 (q : ℝ), h s := hp.integral_comp he h
    _ = ∫ s in Ioc 0 (q : ℝ), h s := integral_Icc_eq_integral_Ioc
    _ = ∫ s : ℝ in 0..(q : ℝ), H s.toNNReal := by
      exact (intervalIntegral.integral_of_le q.property).symm

/-- Convert the static occupation-time equation of `toda_row_link_integrate_forward`
into the real-time equation used by `toda_time_product_forward`. -/
theorem toda_static_forward_real {E : Type*} [MeasurableSpace E]
    (μ : ℝ≥0 → Measure E) (f g : E → ℝ) (T : ℝ≥0)
    (_hf : ∀ q ≤ T, Integrable f (μ q)) (_hg : ∀ q ≤ T, Integrable g (μ q))
    (hi : ∀ q ≤ T, Integrable (fun u : Iic q => ∫ z, g z ∂μ u.1)
      (occupationTimeMeasure q))
    (hforward : ∀ q ≤ T, (∫ z, f z ∂μ q) - (∫ z, f z ∂μ 0) =
      ∫ u : Iic q, ∫ z, g z ∂μ u.1 ∂occupationTimeMeasure q) :
    IntervalIntegrable (fun s : ℝ => ∫ z, g z ∂μ s.toNNReal) volume 0 T ∧
    ∀ t ∈ Icc (0 : ℝ) T,
      (∫ z, f z ∂μ t.toNNReal) - (∫ z, f z ∂μ 0) =
        ∫ s : ℝ in 0..t, ∫ z, g z ∂μ s.toNNReal := by
  -- Apply the same measure transport at the horizon and at each earlier time.
  refine ⟨(toda_occupation_time_real (fun q => ∫ z, g z ∂μ q) T (hi T le_rfl)).1, ?_⟩
  intro t ht
  have hq : t.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr ht.2
  have h := (hforward t.toNNReal hq).trans
    (toda_occupation_time_real (fun q => ∫ z, g z ∂μ q) t.toNNReal (hi t.toNNReal hq)).2
  rw [Real.coe_toNNReal _ ht.1] at h
  exact h

/-- A static test expectation is continuous on the time interval when it satisfies
the real-time form of `toda_row_link_integrate_forward`. -/
theorem toda_static_expectation_continuous {E : Type*} [MeasurableSpace E]
    (μ : ℝ≥0 → Measure E) (f g : E → ℝ) (T : ℝ≥0)
    (_hf : ∀ q ≤ T, Integrable f (μ q)) (_hg : ∀ q ≤ T, Integrable g (μ q))
    (hi : IntervalIntegrable (fun s : ℝ => ∫ z, g z ∂μ s.toNNReal) volume 0 T)
    (hforward : ∀ t ∈ Icc (0 : ℝ) T,
      (∫ z, f z ∂μ t.toNNReal) - (∫ z, f z ∂μ 0) =
        ∫ s : ℝ in 0..t, ∫ z, g z ∂μ s.toNNReal) :
    ContinuousOn (fun t : ℝ => ∫ z, f z ∂μ t.toNNReal) (Icc 0 T) := by
  let V : ℝ → ℝ := (fun _ => ∫ z, f z ∂μ 0) +
    fun t => ∫ s : ℝ in 0..t, ∫ z, g z ∂μ s.toNNReal
  -- The primitive of the integrable generator expectation is continuous.
  have hV : AbsolutelyContinuousOnInterval V 0 (T : ℝ) :=
    (contDiff_const.contDiffOn.absolutelyContinuousOnInterval).add
      (hi.absolutelyContinuousOnInterval_intervalIntegral (by simp))
  have hc : ContinuousOn V (Icc 0 (T : ℝ)) := by
    simpa only [uIcc_of_le (show (0 : ℝ) ≤ T from T.property)] using hV.continuousOn
  -- The static identity identifies that primitive with the expectation.
  apply hc.congr
  intro t ht
  dsimp [V]
  linarith [hforward t ht]

/-- The time-product forward identity for the occupation-time hypothesis of
`toda_row_link_integrate_forward`. -/
theorem toda_time_product_forward_of_occupation {E : Type*} [MeasurableSpace E]
    (μ : ℝ≥0 → Measure E) (f g : E → ℝ) (a : ℝ → ℝ) (T : ℝ≥0)
    (ha : ContDiff ℝ 1 a)
    (hf : ∀ t, Integrable f (μ t)) (hg : ∀ t, Integrable g (μ t))
    (hi : ∀ q ≤ T, Integrable (fun u : Iic q => ∫ z, g z ∂μ u.1)
      (occupationTimeMeasure q))
    (hforward : ∀ q ≤ T, (∫ z, f z ∂μ q) - (∫ z, f z ∂μ 0) =
      ∫ u : Iic q, ∫ z, g z ∂μ u.1 ∂occupationTimeMeasure q) :
    IntervalIntegrable (fun s : ℝ => ∫ z,
      (deriv a s * f z + a s * g z) ∂μ s.toNNReal) volume 0 T ∧
    (∫ z, a T * f z ∂μ T) - (∫ z, a 0 * f z ∂μ 0) =
      ∫ s : ℝ in 0..T, ∫ z, (deriv a s * f z + a s * g z) ∂μ s.toNNReal := by
  -- First transport the accepted static equation and its integrability certificate.
  obtain ⟨hgi, hd⟩ := toda_static_forward_real μ f g T (fun q _ => hf q) (fun q _ => hg q) hi hforward
  -- Apply integration by parts to the real-time primitive.
  exact toda_time_product_forward μ f g a T ha hf hg hgi hd

/-- Uniform first-order time estimate on a common compact support, the local
calculus step extending `toda_time_product_forward` to moving tests, using
`Convex.norm_image_sub_le_of_norm_hasDerivWithin_le`. -/
theorem toda_moving_test_uniform_increment {E : Type*} [PseudoMetricSpace E]
    (K : Set E) (hK : IsCompact K) (T : ℝ) (F D : ℝ → E → ℝ)
    (hD : ContinuousOn (fun p : ℝ × E => D p.1 p.2) (Icc 0 T ×ˢ K))
    (hderiv : ∀ u ∈ Ioo (0 : ℝ) T, ∀ z, HasDerivAt (fun v => F v z) (D u z) u)
    (hzero : ∀ u ∈ Ioo (0 : ℝ) T, ∀ z ∉ K, F u z = 0)
    (t : ℝ) (ht : t ∈ Ioo 0 T) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ s ∈ Ioo (0 : ℝ) T, |s - t| < δ → ∀ z,
      ‖F s z - F t z - (s - t) * D t z‖ ≤ ε * ‖s - t‖ := by
  -- Joint continuity on the compact time-space set gives one modulus for all z.
  have hu := (isCompact_Icc.prod hK).uniformContinuousOn_of_continuous hD
  obtain ⟨δ, hδ, hδu⟩ := Metric.uniformContinuousOn_iff.mp hu ε hε
  refine ⟨δ, hδ, ?_⟩
  intro s hs hst z
  have hinterval : uIcc t s ⊆ Ioo (0 : ℝ) T :=
    ordConnected_Ioo.uIcc_subset ht hs
  have hbound (u : ℝ) (hu : u ∈ uIcc t s) : ‖D u z - D t z‖ ≤ ε := by
    by_cases hz : z ∈ K
    · have hut : |u - t| ≤ |s - t| := by
        rcases le_total t s with hts | hst'
        · rw [uIcc_of_le hts] at hu
          rw [abs_of_nonneg (sub_nonneg.mpr hu.1), abs_of_nonneg (sub_nonneg.mpr hts)]
          linarith [hu.2]
        · rw [uIcc_of_ge hst'] at hu
          rw [abs_of_nonpos (sub_nonpos.mpr hu.2), abs_of_nonpos (sub_nonpos.mpr hst')]
          linarith [hu.1]
      have hui := hinterval hu
      have h := hδu (u,z) ⟨⟨hui.1.le, hui.2.le⟩, hz⟩
        (t,z) ⟨⟨ht.1.le, ht.2.le⟩, hz⟩ (by
          simpa only [Prod.dist_eq, dist_self, Real.dist_eq, max_eq_left (abs_nonneg (u - t))] using lt_of_le_of_lt hut hst)
      simpa only [Real.dist_eq, Real.norm_eq_abs] using h.le
    · have hzD (v : ℝ) (hv : v ∈ Ioo (0 : ℝ) T) : D v z = 0 := by
        have he : (fun w => F w z) =ᶠ[𝓝 v] (fun _ => (0 : ℝ)) :=
          by
            filter_upwards [isOpen_Ioo.mem_nhds hv] with w hw
            exact hzero w hw z hz
        exact (hderiv v hv z).unique ((hasDerivAt_const v (0 : ℝ)).congr_of_eventuallyEq he)
      rw [hzD u (hinterval hu), hzD t ht, sub_self, norm_zero]
      exact hε.le
  -- Subtract the tangent and apply the mean value estimate on the segment.
  have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun u : ℝ => F u z - (u - t) * D t z)
    (f' := fun u : ℝ => D u z - D t z)
    (fun u hu => by
      have hh := ((hderiv u (hinterval hu) z).sub
      (((hasDerivAt_id u).sub_const t).mul_const (D t z)))
      have heq : ((fun v => F v z) - fun v => (id v - t) * D t z) =
          (fun v => F v z - (v - t) * D t z) := by
        ext v
        simp only [Pi.sub_apply, id_eq]
      rw [heq] at hh
      simpa only [one_mul] using hh.hasDerivWithinAt)
    hbound (convex_uIcc t s) left_mem_uIcc right_mem_uIcc
  have heq : F s z - F t z - (s - t) * D t z =
      F s z - (s - t) * D t z - (F t z - (t - t) * D t z) := by ring
  rw [heq]
  exact hm

/-- Integrating the uniform time-increment estimate from
`toda_moving_test_uniform_increment` against a probability preserves its bound,
by `MeasureTheory.norm_integral_le_of_norm_le_const`. -/
theorem toda_moving_test_integrated_increment {E : Type*} [PseudoMetricSpace E]
    [MeasurableSpace E] (K : Set E) (hK : IsCompact K) (T : ℝ)
    (F D : ℝ → E → ℝ)
    (hD : ContinuousOn (fun p : ℝ × E => D p.1 p.2) (Icc 0 T ×ˢ K))
    (hderiv : ∀ u ∈ Ioo (0 : ℝ) T, ∀ z, HasDerivAt (fun v => F v z) (D u z) u)
    (hzero : ∀ u ∈ Ioo (0 : ℝ) T, ∀ z ∉ K, F u z = 0)
    (t : ℝ) (ht : t ∈ Ioo 0 T) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ s ∈ Ioo (0 : ℝ) T, |s - t| < δ →
      ∀ (ν : Measure E) [IsProbabilityMeasure ν],
        Integrable (F s) ν → Integrable (F t) ν → Integrable (D t) ν →
        ‖(∫ z, F s z ∂ν) - (∫ z, F t z ∂ν) -
          (s - t) * (∫ z, D t z ∂ν)‖ ≤ ε * ‖s - t‖ := by
  -- The same compact-support modulus applies before and after integration.
  obtain ⟨δ, hδ, hbound⟩ :=
    toda_moving_test_uniform_increment K hK T F D hD hderiv hzero t ht ε hε
  refine ⟨δ, hδ, ?_⟩
  intro s hs hst ν _ hFs hFt hDt
  have hi : Integrable (fun z => F s z - F t z) ν := hFs.sub hFt
  have he : (∫ z, F s z ∂ν) - (∫ z, F t z ∂ν) -
      (s - t) * (∫ z, D t z ∂ν) =
      ∫ z, F s z - F t z - (s - t) * D t z ∂ν := by
    rw [integral_sub hi (hDt.const_mul _), integral_sub hFs hFt, integral_const_mul]
  -- A probability measure has total mass one, so it does not enlarge the bound.
  rw [he]
  simpa only [probReal_univ, mul_one] using
    (norm_integral_le_of_norm_le_const (μ := ν)
      (Filter.Eventually.of_forall (hbound s hs hst)))

private theorem moving_expectation_continuous {E : Type*} [PseudoMetricSpace E]
    [MeasurableSpace E] (μ : ℝ≥0 → Measure E) (hp : ∀ q, IsProbabilityMeasure (μ q))
    (K : Set E) (hK : IsCompact K) (T : ℝ) (H : ℝ → E → ℝ)
    (hH : ContinuousOn (fun p : ℝ × E => H p.1 p.2) (Icc 0 T ×ˢ K))
    (hz : ∀ u ∈ Icc (0 : ℝ) T, ∀ z ∉ K, H u z = 0)
    (hi : ∀ u ∈ Icc (0 : ℝ) T, ∀ q, Integrable (H u) (μ q))
    (hc : ∀ u ∈ Icc (0 : ℝ) T,
      ContinuousOn (fun s : ℝ => ∫ z, H u z ∂μ s.toNNReal) (Icc 0 T)) :
    ContinuousOn (fun s : ℝ => ∫ z, H s z ∂μ s.toNNReal) (Icc 0 T) := by
  -- Compactness gives a uniform spatial modulus for the change of the test.
  have hu := (isCompact_Icc.prod hK).uniformContinuousOn_of_continuous hH
  intro t ht
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ, hδ, hmod⟩ := Metric.uniformContinuousOn_iff.mp hu (ε / 2) (by positivity)
  have hball : {s : ℝ | dist s t < δ} ∈ 𝓝[Icc 0 T] t :=
    nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ))
  have hfixed := Metric.tendsto_nhds.mp (hc t ht t ht) (ε / 2) (by positivity)
  filter_upwards [hball, self_mem_nhdsWithin, hfixed] with s hs hsi hfix
  let := hp s.toNNReal
  have hb (z : E) : ‖H s z - H t z‖ ≤ ε / 2 := by
    by_cases hzk : z ∈ K
    · have hh := hmod (s, z) ⟨hsi, hzk⟩ (t, z) ⟨ht, hzk⟩ (by
        simpa only [Prod.dist_eq, dist_self, max_eq_left dist_nonneg] using hs)
      exact (by simpa only [Real.dist_eq, Real.norm_eq_abs] using hh.le)
    · rw [hz s hsi z hzk, hz t ht z hzk, sub_self, norm_zero]
      positivity
  -- A probability measure preserves the uniform bound on the fiber difference.
  have hbint : ‖(∫ z, H s z ∂μ s.toNNReal) - (∫ z, H t z ∂μ s.toNNReal)‖ ≤ ε / 2 := by
    rw [← integral_sub (hi s hsi _) (hi t ht _)]
    simpa only [probReal_univ, mul_one] using
      (norm_integral_le_of_norm_le_const (μ := μ s.toNNReal) (Eventually.of_forall hb))
  -- Split into a uniformly small fiber change and the continuous fixed expectation.
  calc
    dist (∫ z, H s z ∂μ s.toNNReal) (∫ z, H t z ∂μ t.toNNReal) ≤
        dist (∫ z, H s z ∂μ s.toNNReal) (∫ z, H t z ∂μ s.toNNReal) +
        dist (∫ z, H t z ∂μ s.toNNReal) (∫ z, H t z ∂μ t.toNNReal) := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add_of_le_of_lt (by simpa only [dist_eq_norm] using hbint) hfix
    _ = ε := by ring

private theorem moving_expectation_hasDerivAt {E : Type*} [PseudoMetricSpace E]
    [MeasurableSpace E] (K : Set E) (hK : IsCompact K) (T : ℝ) (F D : ℝ → E → ℝ)
    (μ : ℝ≥0 → Measure E) (hp : ∀ q, IsProbabilityMeasure (μ q))
    (hD : ContinuousOn (fun p : ℝ × E => D p.1 p.2) (Icc 0 T ×ˢ K))
    (hd : ∀ u ∈ Ioo (0 : ℝ) T, ∀ z, HasDerivAt (fun v => F v z) (D u z) u)
    (hz : ∀ u ∈ Ioo (0 : ℝ) T, ∀ z ∉ K, F u z = 0)
    (hiF : ∀ u ∈ Icc (0 : ℝ) T, ∀ q, Integrable (F u) (μ q))
    (hiD : ∀ u ∈ Icc (0 : ℝ) T, ∀ q, Integrable (D u) (μ q))
    (t b : ℝ) (ht : t ∈ Ioo 0 T)
    (hst : HasDerivAt (fun s : ℝ => ∫ z, F t z ∂μ s.toNNReal) b t)
    (hct : ContinuousAt (fun s : ℝ => ∫ z, D t z ∂μ s.toNNReal) t) :
    HasDerivAt (fun s : ℝ => ∫ z, F s z ∂μ s.toNNReal)
      ((∫ z, D t z ∂μ t.toNNReal) + b) t := by
  let A : ℝ → ℝ := fun s => ∫ z, F t z ∂μ s.toNNReal
  let B : ℝ → ℝ := fun s => ∫ z, F s z ∂μ s.toNNReal
  let C : ℝ → ℝ := fun s => ∫ z, D t z ∂μ s.toNNReal
  -- Divide the integrated uniform residual by the nonzero time increment.
  have hres : Tendsto (fun s => (B s - A s) / (s - t) - C s) (𝓝[≠] t) (𝓝 0) := by
    -- Restrict to distinct interior times where the uniform residual applies.
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨δ, hδ, hb⟩ := toda_moving_test_integrated_increment K hK T F D hD hd hz
      t ht (ε / 2) (by positivity)
    have hb1 : {s : ℝ | |s - t| < δ} ∈ 𝓝[≠] t :=
      nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ))
    have hb2 : Ioo (0 : ℝ) T ∈ 𝓝[≠] t :=
      nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds ht)
    filter_upwards [hb1, hb2, self_mem_nhdsWithin] with s hs hsi hne
    have hsne : s - t ≠ 0 := sub_ne_zero.mpr (by
      simpa only [mem_compl_iff, mem_singleton_iff] using hne)
    let := hp s.toNNReal
    have h := hb s hsi hs (μ s.toNNReal) (hiF s (mem_Icc_of_Ioo hsi) _)
      (hiF t (mem_Icc_of_Ioo ht) _) (hiD t (mem_Icc_of_Ioo ht) _)
    have heq : (B s - A s) / (s - t) - C s =
        (B s - A s - (s - t) * C s) / (s - t) := by field_simp
    rw [Real.dist_eq, sub_zero, heq, abs_div]
    have hh : ‖B s - A s - (s - t) * C s‖ / ‖s - t‖ ≤ ε / 2 :=
      (div_le_iff₀ (norm_pos_iff.mpr hsne)).2 h
    simpa only [Real.norm_eq_abs] using lt_of_le_of_lt hh (by linarith : ε / 2 < ε)
  -- Add the static slope and the continuous fixed derivative expectation.
  have hc : Tendsto C (𝓝[≠] t) (𝓝 (C t)) := hct.tendsto.mono_left nhdsWithin_le_nhds
  have hst' : Tendsto (slope A t) (𝓝[≠] t) (𝓝 b) := hst.tendsto_slope
  have hsum := (hres.add hc).add hst'
  have heq : (fun s => ((B s - A s) / (s - t) - C s) + C s + slope A t s)
      =ᶠ[𝓝[≠] t] slope B t := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hne : s - t ≠ 0 := sub_ne_zero.mpr (by
      simpa only [mem_compl_iff, mem_singleton_iff] using hs)
    have heq0 : B t = A t := rfl
    simp only [slope_def_module, smul_eq_mul]
    rw [heq0]
    field_simp
    ring
  apply hasDerivAt_iff_tendsto_slope.mpr
  simpa only [zero_add] using hsum.congr' heq

/-- The real-time form of `toda_row_link_integrate_forward` extends to moving
tests in an explicit smooth compact class `C`. The derivative and generator
fibers belong to the same class; their joint continuity and common support are
retained as certificates. No continuity assumption on the probability curve is needed. -/
theorem toda_time_dependent_forward {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : ℝ≥0 → Measure E) (hp : ∀ q, IsProbabilityMeasure (μ q))
    (C : Set (E → ℝ)) (hC : ∀ f ∈ C, ContDiff ℝ ∞ f ∧ HasCompactSupport f)
    (G : (E → ℝ) → E → ℝ) (T : ℝ≥0)
    (hstatic : ∀ f ∈ C,
      (∀ q ≤ T, Integrable (G f) (μ q)) ∧
      IntervalIntegrable (fun s : ℝ => ∫ z, G f z ∂μ s.toNNReal) volume 0 T ∧
      ∀ t ∈ Icc (0 : ℝ) T, (∫ z, f z ∂μ t.toNNReal) - (∫ z, f z ∂μ 0) =
        ∫ s : ℝ in 0..t, ∫ z, G f z ∂μ s.toNNReal)
    (K : Set E) (hK : IsCompact K) (F D : ℝ → E → ℝ)
    (htest : ∀ u ∈ Icc (0 : ℝ) T, F u ∈ C ∧ D u ∈ C ∧ G (F u) ∈ C)
    (hF : ContinuousOn (fun p : ℝ × E => F p.1 p.2) (Icc 0 (T : ℝ) ×ˢ K))
    (hD : ContinuousOn (fun p : ℝ × E => D p.1 p.2) (Icc 0 (T : ℝ) ×ˢ K))
    (hG : ContinuousOn (fun p : ℝ × E => G (F p.1) p.2) (Icc 0 (T : ℝ) ×ˢ K))
    (hz : ∀ u ∈ Icc (0 : ℝ) T, ∀ z ∉ K,
      F u z = 0 ∧ D u z = 0 ∧ G (F u) z = 0)
    (hd : ∀ u ∈ Ioo (0 : ℝ) T, ∀ z, HasDerivAt (fun v => F v z) (D u z) u) :
    (∀ t ∈ Icc (0 : ℝ) T, Integrable (fun z => D t z + G (F t) z) (μ t.toNNReal)) ∧
    IntervalIntegrable (fun s : ℝ => ∫ z, (D s z + G (F s) z) ∂μ s.toNNReal) volume 0 T ∧
    (∫ z, F T z ∂μ T) - (∫ z, F 0 z ∂μ 0) =
      ∫ s : ℝ in 0..T, ∫ z, (D s z + G (F s) z) ∂μ s.toNNReal := by
  -- Smooth compact tests are integrable against every probability in the curve.
  have hi (f : E → ℝ) (hf : f ∈ C) (q : ℝ≥0) : Integrable f (μ q) := by
    let := hp q
    exact (hC f hf).1.continuous.integrable_of_hasCompactSupport (hC f hf).2
  -- Every fixed class member has a continuous expectation by its static equation.
  have hc (f : E → ℝ) (hf : f ∈ C) :=
    toda_static_expectation_continuous μ f (G f) T
      (fun q _ => hi f hf q) (hstatic f hf).1 (hstatic f hf).2.1 (hstatic f hf).2.2
  have hcF := moving_expectation_continuous μ hp K hK T F hF
    (fun u hu z hzk => (hz u hu z hzk).1)
    (fun u hu => hi _ (htest u hu).1) (fun u hu => hc _ (htest u hu).1)
  have hcD := moving_expectation_continuous μ hp K hK T D hD
    (fun u hu z hzk => (hz u hu z hzk).2.1)
    (fun u hu => hi _ (htest u hu).2.1) (fun u hu => hc _ (htest u hu).2.1)
  have hcG := moving_expectation_continuous μ hp K hK T (fun u => G (F u)) hG
    (fun u hu z hzk => (hz u hu z hzk).2.2)
    (fun u hu => hi _ (htest u hu).2.2) (fun u hu => hc _ (htest u hu).2.2)
  have hsum (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
      (∫ z, D t z + G (F t) z ∂μ t.toNNReal) =
        (∫ z, D t z ∂μ t.toNNReal) + (∫ z, G (F t) z ∂μ t.toNNReal) :=
    integral_add (hi _ (htest t ht).2.1 _) (hi _ (htest t ht).2.2 _)
  have hcSum : ContinuousOn (fun s : ℝ => ∫ z, D s z + G (F s) z ∂μ s.toNNReal)
      (Icc 0 T) := (hcD.add hcG).congr hsum
  have hiSum : IntervalIntegrable (fun s : ℝ => ∫ z, D s z + G (F s) z ∂μ s.toNNReal)
      volume 0 T := hcSum.intervalIntegrable_of_Icc T.property
  -- FTC differentiates the fixed-test primitive at each interior time.
  have hder (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) T) :
      HasDerivAt (fun s : ℝ => ∫ z, F s z ∂μ s.toNNReal)
        (∫ z, D t z + G (F t) z ∂μ t.toNNReal) t := by
    have htc := mem_Icc_of_Ioo ht
    have hn : Icc (0 : ℝ) T ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
    have hcg := hc _ (htest t htc).2.2
    have hgi := (hstatic (F t) (htest t htc).1).2.1
    have hgit : IntervalIntegrable (fun s : ℝ => ∫ z, G (F t) z ∂μ s.toNNReal) volume 0 t :=
      hgi.mono_set (by
        simpa only [uIcc_of_le ht.1.le,
          uIcc_of_le (show (0 : ℝ) ≤ T from T.property)] using
          (Icc_subset_Icc le_rfl ht.2.le : Icc (0 : ℝ) t ⊆ Icc 0 (T : ℝ)))
    have hprim := intervalIntegral.integral_hasDerivAt_right hgit
      ⟨Icc 0 (T : ℝ), hn,
        ((intervalIntegrable_iff_integrableOn_Icc_of_le (show (0 : ℝ) ≤ T from T.property)).1
          hgi).aestronglyMeasurable⟩ (hcg.continuousAt hn)
    have hst : HasDerivAt (fun s : ℝ => ∫ z, F t z ∂μ s.toNNReal)
        (∫ z, G (F t) z ∂μ t.toNNReal) t := by
      -- The static equation identifies the expectation locally with this primitive.
      have heq : (fun s : ℝ => (∫ z, F t z ∂μ 0) +
          ∫ u : ℝ in 0..s, ∫ z, G (F t) z ∂μ u.toNNReal) =ᶠ[𝓝 t]
          (fun s : ℝ => ∫ z, F t z ∂μ s.toNNReal) := by
        filter_upwards [hn] with s hs
        linarith [(hstatic (F t) (htest t htc).1).2.2 s hs]
      exact (hprim.const_add _).congr_of_eventuallyEq heq.symm
    -- The uniform residual supplies the moving slope; add the static slope.
    rw [hsum t htc]
    exact moving_expectation_hasDerivAt K hK T F D μ hp hD hd
      (fun u hu z hzk => (hz u (mem_Icc_of_Ioo hu) z hzk).1)
      (fun u hu => hi _ (htest u hu).1) (fun u hu => hi _ (htest u hu).2.1)
      t _ ht hst ((hc _ (htest t htc).2.1).continuousAt hn)
  -- Closed-interval continuity and the interior derivative include the case T = 0.
  refine ⟨fun t ht => (hi _ (htest t ht).2.1 _).add (hi _ (htest t ht).2.2 _), hiSum, ?_⟩
  have hfinish := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (show (0 : ℝ) ≤ T from T.property) hcF hder hiSum
  rw [Real.toNNReal_coe, Real.toNNReal_zero] at hfinish
  exact hfinish.symm

/-- Apply `toda_time_dependent_forward` to the integrability and static equation
returned by either forward identity in `exists_toda_row_link_two_forward_identities`,
after identifying its initial law with `μ 0`. The generator is passed unchanged. -/
theorem toda_time_dependent_forward_of_occupation {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : ℝ≥0 → Measure E) (hp : ∀ q, IsProbabilityMeasure (μ q))
    (C : Set (E → ℝ)) (hC : ∀ f ∈ C, ContDiff ℝ ∞ f ∧ HasCompactSupport f)
    (G : (E → ℝ) → E → ℝ) (T : ℝ≥0)
    (hstatic : ∀ f ∈ C, ∀ q ≤ T,
      Integrable f (μ q) ∧ Integrable f (μ 0) ∧
      (∀ u : Iic q, Integrable (G f) (μ u.1)) ∧
      Integrable (fun u : Iic q => ∫ z, G f z ∂μ u.1) (occupationTimeMeasure q) ∧
      (∫ z, f z ∂μ q) - (∫ z, f z ∂μ 0) =
        ∫ u : Iic q, ∫ z, G f z ∂μ u.1 ∂occupationTimeMeasure q)
    (K : Set E) (hK : IsCompact K) (F D : ℝ → E → ℝ)
    (htest : ∀ u ∈ Icc (0 : ℝ) T, F u ∈ C ∧ D u ∈ C ∧ G (F u) ∈ C)
    (hF : ContinuousOn (fun p : ℝ × E => F p.1 p.2) (Icc 0 (T : ℝ) ×ˢ K))
    (hD : ContinuousOn (fun p : ℝ × E => D p.1 p.2) (Icc 0 (T : ℝ) ×ˢ K))
    (hG : ContinuousOn (fun p : ℝ × E => G (F p.1) p.2) (Icc 0 (T : ℝ) ×ˢ K))
    (hz : ∀ u ∈ Icc (0 : ℝ) T, ∀ z ∉ K,
      F u z = 0 ∧ D u z = 0 ∧ G (F u) z = 0)
    (hd : ∀ u ∈ Ioo (0 : ℝ) T, ∀ z, HasDerivAt (fun v => F v z) (D u z) u) :
    (∀ t ∈ Icc (0 : ℝ) T, Integrable (fun z => D t z + G (F t) z) (μ t.toNNReal)) ∧
    IntervalIntegrable (fun s : ℝ => ∫ z, (D s z + G (F s) z) ∂μ s.toNNReal) volume 0 T ∧
    (∫ z, F T z ∂μ T) - (∫ z, F 0 z ∂μ 0) =
      ∫ s : ℝ in 0..T, ∫ z, (D s z + G (F s) z) ∂μ s.toNNReal := by
  -- Reuse occupation-time transport, including its actual integrability certificate.
  have hreal (f : E → ℝ) (hf : f ∈ C) := toda_static_forward_real μ f (G f) T
    (fun q hq => (hstatic f hf q hq).1)
    (fun q hq => (hstatic f hf q hq).2.2.1 ⟨q, le_rfl⟩)
    (fun q hq => (hstatic f hf q hq).2.2.2.1)
    (fun q hq => (hstatic f hf q hq).2.2.2.2)
  -- Retain the spatial generator integrability supplied by the same static certificate.
  have hgen (f : E → ℝ) (hf : f ∈ C) (q : ℝ≥0) (hq : q ≤ T) : Integrable (G f) (μ q) :=
    (hstatic f hf q hq).2.2.1 ⟨q, le_rfl⟩
  exact toda_time_dependent_forward μ hp C hC G T (fun f hf => ⟨hgen f hf, hreal f hf⟩)
    K hK F D htest hF hD hG hz hd

end PathLaws.Polymer.OCY
