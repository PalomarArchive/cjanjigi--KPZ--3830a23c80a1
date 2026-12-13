module

public import PathLaws.Polymer.OCY.TodaRowLiftJointDynkin
public import PathLaws.Measure.Scheffe

@[expose] public section

open MeasureTheory Filter
open scoped Topology

namespace PathLaws.Polymer.OCY

/-- The density and evaluation terms in the fixed-horizon marginal from
`toda_row_lift_fixed_horizon_marginal` converge under a common driver law. -/
private theorem toda_row_lift_weighted_integral_tendsto {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (r : ℕ → Ω → ℝ) (r₀ : Ω → ℝ)
    (v : ℕ → Ω → ℝ) (v₀ : Ω → ℝ) (C : ℝ)
    (hr : ∀ k, Integrable (r k) μ) (hr₀ : Integrable r₀ μ)
    (hrpos : ∀ k, 0 ≤ᵐ[μ] r k) (hr₀pos : 0 ≤ᵐ[μ] r₀)
    (hrlim : ∀ᵐ a ∂μ, Tendsto (fun k => r k a) atTop (𝓝 (r₀ a)))
    (hrmass : Tendsto (fun k => ∫ a, r k a ∂μ) atTop (𝓝 (∫ a, r₀ a ∂μ)))
    (hv : ∀ k, AEStronglyMeasurable (v k) μ)
    (hvbound : ∀ k, ∀ᵐ a ∂μ, ‖v k a‖ ≤ C)
    (hvlim : ∀ᵐ a ∂μ, Tendsto (fun k => v k a) atTop (𝓝 (v₀ a))) :
    Tendsto (fun k => ∫ a, r k a * v k a ∂μ) atTop
      (𝓝 (∫ a, r₀ a * v₀ a ∂μ)) := by
  -- Scheffé controls the change of density in L1.
  obtain ⟨hdiff, hL1⟩ :=
    PathLaws.tendsto_integral_abs_sub_of_ae_tendsto_of_integral_tendsto
      μ r r₀ hr hr₀ hrpos hr₀pos hrlim hrmass
  have hmov (k : ℕ) : Integrable (fun a => (r k a - r₀ a) * v k a) μ := by
    apply Integrable.mono' ((hdiff k).const_mul C)
    · exact (((hr k).sub hr₀).aestronglyMeasurable.mul (hv k))
    · filter_upwards [hvbound k] with a ha
      rw [Real.norm_eq_abs, abs_mul, abs_sub_comm]
      have : 0 ≤ |r k a - r₀ a| := abs_nonneg _
      rw [abs_sub_comm]
      simpa only [Real.norm_eq_abs, mul_comm] using
        mul_le_mul_of_nonneg_left ha this
  -- The fixed density dominates the moving evaluation.
  have hfixed : Tendsto (fun k => ∫ a, r₀ a * v k a ∂μ) atTop
      (𝓝 (∫ a, r₀ a * v₀ a ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun a => C * |r₀ a|)
      (fun k => hr₀.aestronglyMeasurable.mul (hv k)) (hr₀.abs.const_mul C)
    · intro k
      filter_upwards [hvbound k] with a ha
      simp only [Pi.mul_apply, Real.norm_eq_abs, abs_mul]
      simpa only [Real.norm_eq_abs, mul_comm] using
        mul_le_mul_of_nonneg_left ha (abs_nonneg (r₀ a))
    · filter_upwards [hvlim] with a ha
      exact tendsto_const_nhds.mul ha
  have hmovlim : Tendsto (fun k => ∫ a, (r k a - r₀ a) * v k a ∂μ) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ (by simpa only [mul_zero] using hL1.const_mul C)
    filter_upwards with k
    calc
      ‖∫ a, (r k a - r₀ a) * v k a ∂μ‖ ≤
          ∫ a, ‖(r k a - r₀ a) * v k a‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ a, C * |r k a - r₀ a| ∂μ := by
        apply integral_mono_ae (hmov k).norm ((hdiff k).const_mul C)
        filter_upwards [hvbound k] with a ha
        simp only [Real.norm_eq_abs, abs_mul]
        simpa only [Real.norm_eq_abs, mul_comm] using
          mul_le_mul_of_nonneg_left ha (abs_nonneg (r k a - r₀ a))
      _ = C * ∫ a, |r k a - r₀ a| ∂μ := integral_const_mul _ _
  have hsum := hmovlim.add hfixed
  simp only [zero_add] at hsum
  convert hsum using 1
  ext k
  rw [← integral_add (hmov k) (by
    apply Integrable.mono' (hr₀.abs.const_mul C)
    · exact hr₀.aestronglyMeasurable.mul (hv k)
    · filter_upwards [hvbound k] with a ha
      simp only [Real.norm_eq_abs, abs_mul]
      simpa only [Real.norm_eq_abs, mul_comm] using
        mul_le_mul_of_nonneg_left ha (abs_nonneg (r₀ a)))]
  apply integral_congr_ae
  filter_upwards with a
  ring

/-- The fixed-driver expectation is continuous and its weighted integrand is
integrable under pointwise parameter continuity, normalized densities and bounded
measurable evaluations. This Scheffé continuity argument is used by
`toda_row_lift_semigroup_continuous`, with the endpoint law supplied by
`toda_row_lift_fixed_horizon_marginal`. -/
theorem weighted_integral_continuous_of_pointwise
    {A Ω : Type*} [TopologicalSpace A] [SequentialSpace A]
    [MeasurableSpace Ω]
    (μ : Measure Ω) (r v : A × Ω → ℝ) (C : ℝ)
    (hrc : ∀ a, Continuous (fun p => r (p, a)))
    (hvc : ∀ a, Continuous (fun p => v (p, a)))
    (hvm : ∀ p, AEStronglyMeasurable (fun a => v (p, a)) μ)
    (hr : ∀ p, Integrable (fun a => r (p, a)) μ)
    (hrpos : ∀ p a, 0 ≤ r (p, a))
    (hrmass : ∀ p, (∫ a, r (p, a) ∂μ) = 1)
    (hvbound : ∀ p a, ‖v (p, a)‖ ≤ C) :
    (∀ p, Integrable (fun a => r (p, a) * v (p, a)) μ) ∧
      Continuous (fun p => ∫ a, r (p, a) * v (p, a) ∂μ) := by
  constructor
  -- Dominate the weighted product by the integrable density times the uniform bound.
  · intro p
    apply Integrable.mono' ((hr p).norm.const_mul C)
    · exact (hr p).aestronglyMeasurable.mul (hvm p)
    · filter_upwards [ae_of_all μ (hvbound p)] with a ha
      simp only [Real.norm_eq_abs, abs_mul]
      simpa only [Real.norm_eq_abs, mul_comm] using
        mul_le_mul_of_nonneg_left ha (abs_nonneg (r (p, a)))
  -- Sequential continuity reduces the claim to Scheffé and dominated convergence.
  · apply SeqContinuous.continuous
    intro x p hx
    apply toda_row_lift_weighted_integral_tendsto μ (fun k a => r (x k, a))
      (fun a => r (p, a)) (fun k a => v (x k, a)) (fun a => v (p, a)) C
    · exact fun k => hr (x k)
    · exact hr p
    · exact fun k => ae_of_all _ (hrpos (x k))
    · exact ae_of_all _ (hrpos p)
    · exact ae_of_all _ fun a => ((hrc a).tendsto p).comp hx
    · simpa only [hrmass] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1))
    · exact fun k => hvm (x k)
    · exact fun k => ae_of_all _ (hvbound (x k))
    · exact ae_of_all _ fun a => ((hvc a).tendsto p).comp hx

/-- The jointly continuous specialization used by
`toda_row_lift_fixed_horizon_marginal`. -/
private theorem toda_row_lift_weighted_integral_continuous
    {A Ω : Type*} [TopologicalSpace A] [SequentialSpace A]
    [TopologicalSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
    (μ : Measure Ω) (r v : A × Ω → ℝ) (C : ℝ)
    (hrc : Continuous r) (hvc : Continuous v)
    (hr : ∀ p, Integrable (fun a => r (p, a)) μ)
    (hrpos : ∀ p a, 0 ≤ r (p, a))
    (hrmass : ∀ p, (∫ a, r (p, a) ∂μ) = 1)
    (hvbound : ∀ p a, ‖v (p, a)‖ ≤ C) :
    Continuous (fun p => ∫ a, r (p, a) * v (p, a) ∂μ) := by
  -- Restrict joint continuity to parameter and sample sections.
  exact (weighted_integral_continuous_of_pointwise μ r v C
    (fun a => hrc.comp (continuous_id.prodMk continuous_const))
    (fun a => hvc.comp (continuous_id.prodMk continuous_const))
    (fun p => ((hvc.comp (continuous_const.prodMk continuous_id)).measurable).aestronglyMeasurable)
    hr hrpos hrmass hvbound).2

open ProbabilityTheory Set
open scoped NNReal ContDiff
open RowLiftAux

open Classical in
/-- The fixed-horizon marginal in `toda_row_lift_joint_semigroup_dynkin`
has jointly continuous bounded continuous expectations on each time slab. -/
private theorem toda_row_lift_semigroup_slab_continuous (n : ℕ)
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun u w => w u) W.toMeasure)
    (H : ℝ≥0) (g : TodaState (n + 1) × TodaState n → ℝ)
    (hg : Continuous g) (C : ℝ) (hC : ∀ z, ‖g z‖ ≤ C) :
    let P := Classical.choose (toda_row_lift_joint_semigroup_dynkin n W hW)
    Continuous (fun p : {q : ℝ≥0 × (TodaState (n + 1) × TodaState n) // q.1 ≤ H} =>
      ∫ x, g x ∂P p.1.1 p.1.2) := by
  classical
  intro P
  let U := TodaState (n + 1)
  let V := TodaState n
  let Ω := InputPaths n × C(ℝ≥0, ℝ)
  let A := {q : ℝ≥0 × (U × V) // q.1 ≤ H}
  let ψ := Classical.choose (exists_finite_start_toda_row_lift_stopped_mesh n)
  let F := Classical.choose (exists_toda_row_lift_path n)
  let S := fun (t : ℝ≥0) (y : V) (v : InputPaths n) =>
    (⟨fun u => WithLp.toLp 2 (fun i => y i + v i (0 + u.1)),
      (PiLp.continuous_toLp 2 (fun _ : Fin (n + 1) => ℝ)).comp
        (continuous_pi fun i => continuous_const.add
          ((v i).continuous.comp (continuous_const.add continuous_subtype_val)))⟩ :
      C(Iic t, EuclideanSpace ℝ (Fin (n + 1))))
  let R := fun (y : V) (v : InputPaths n) =>
    Real.exp (-(∫ r : ℝ in 0..(H : ℝ), ∑ i : Fin n,
      Real.exp ((y i.succ + v i.succ r.toNNReal) -
        (y i.castSucc + v i.castSucc r.toNNReal)))) *
      ψ (fun i => y i + v i H) / ψ y
  let μ : Measure Ω := (brownianInputLaw n W).prod W.toMeasure
  let E := fun (p : A) (a : Ω) =>
    (F H p.1.2.1 (S H p.1.2.2 a.1) (scalarArc 0 H a.2) ⟨p.1.1, p.2⟩,
      fun i => S H p.1.2.2 a.1 ⟨p.1.1, p.2⟩ i)
  let r : A × Ω → ℝ := fun q => R q.1.1.2.2 q.2.1
  let v : A × Ω → ℝ := fun q => g (E q.1 q.2)
  obtain ⟨hψ, hval, _⟩ := Classical.choose_spec (exists_finite_start_toda_row_lift_stopped_mesh n)
  -- The fixed-horizon density is normalized for every start.
  have hn (p : A) : Integrable (fun a => r (p, a)) μ ∧
      (∫ a, r (p, a) ∂μ) = 1 :=
    toda_row_lift_driver_density_normalized n ψ hval W hW H p.1.2
  have hr : Continuous r := by
    have hmap : Continuous (fun q : A × Ω => (q.1.1.2.2, (H, q.2.1))) :=
      (continuous_fst.subtype_val.snd.snd).prodMk (continuous_const.prodMk continuous_snd.fst)
    have hc := (toda_row_lift_density_joint_continuous n ψ hval).comp hmap
    dsimp only [Function.comp_def] at hc
    change Continuous r at hc
    exact hc
  have hp (p : A) (a : Ω) : 0 ≤ r (p, a) := by
    exact div_nonneg (mul_nonneg (Real.exp_pos _).le (hval _).2.1.le) (hval _).2.1.le
  -- The single fixed-horizon path is continuous in start, driver and time.
  have hE : Continuous (fun q : A × Ω => E q.1 q.2) := by
    exact (toda_row_lift_joint_path_continuous n H).comp
      (((continuous_fst.subtype_val.snd).prodMk continuous_snd).prodMk
        (continuous_fst.subtype_val.fst.subtype_mk _))
  have hv : Continuous v := hg.comp hE
  have hc := toda_row_lift_weighted_integral_continuous μ r v C hr hv
    (fun p => (hn p).1) hp (fun p => (hn p).2) (fun p a => hC (E p a))
  -- The accepted marginal pushes this same weighted driver law to the kernel.
  have hmarg := (Classical.choose_spec (toda_row_lift_joint_semigroup_dynkin n W hW)).2.2.2.1
  have heq (p : A) : (∫ a, r (p, a) * v (p, a) ∂μ) = ∫ x, g x ∂P p.1.1 p.1.2 := by
    let M := ((brownianInputLaw n W).withDensity (fun a => ENNReal.ofReal (R p.1.2.2 a))).prod W.toMeasure
    have hR : Measurable (R p.1.2.2) := by
      exact ((toda_row_lift_density_joint_continuous n ψ hval).comp
        (continuous_const.prodMk (continuous_const.prodMk continuous_id))).measurable
    have hM : M = μ.withDensity (fun a => ENNReal.ofReal (r (p, a))) := prod_withDensity_left hR.ennreal_ofReal
    have hMmap : M.map (E p) = P p.1.1 p.1.2 := hmarg H p.1.2 ⟨p.1.1, p.2⟩
    have hEm : Measurable (E p) := (hE.comp (continuous_const.prodMk continuous_id)).measurable
    have hRm : Measurable (fun a : Ω => r (p, a)) := hR.comp measurable_fst
    rw [← hMmap, integral_map_of_stronglyMeasurable hEm hg.measurable.stronglyMeasurable, hM,
      integral_withDensity_eq_integral_toReal_smul
        hRm.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    symm
    apply integral_congr_ae
    filter_upwards with a
    rw [ENNReal.toReal_ofReal (hp p a), smul_eq_mul]
  simpa only [heq] using hc

open Classical in
/-- The bounded continuous expectations of the kernel selected by
`toda_row_lift_joint_semigroup_dynkin` are jointly continuous at all nonnegative times. -/
theorem toda_row_lift_semigroup_continuous (n : ℕ)
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun u w => w u) W.toMeasure)
    (g : TodaState (n + 1) × TodaState n → ℝ)
    (hg : Continuous g) (C : ℝ) (hC : ∀ z, ‖g z‖ ≤ C) :
    let P := Classical.choose (toda_row_lift_joint_semigroup_dynkin n W hW)
    (∀ t z, Integrable g (P t z)) ∧
    Continuous (fun p : ℝ≥0 × (TodaState (n + 1) × TodaState n) =>
      ∫ x, g x ∂P p.1 p.2) := by
  classical
  intro P
  constructor
  · intro t z
    let : IsMarkovKernel (P t) := (Classical.choose_spec (toda_row_lift_joint_semigroup_dynkin n W hW)).1 t
    exact Integrable.mono' (integrable_const C) hg.measurable.stronglyMeasurable.aestronglyMeasurable
      (ae_of_all _ hC)
  · apply continuous_iff_continuousAt.mpr
    intro p
    -- Choose one cap strictly beyond the time of interest.
    let H : ℝ≥0 := p.1 + 1
    have hp : p.1 < H := lt_add_of_pos_right _ zero_lt_one
    let clip := fun q : ℝ≥0 × (TodaState (n + 1) × TodaState n) =>
      (⟨(min q.1 H, q.2), min_le_right _ _⟩ :
        {q : ℝ≥0 × (TodaState (n + 1) × TodaState n) // q.1 ≤ H})
    have hclip : Continuous clip :=
      ((continuous_fst.min continuous_const).prodMk continuous_snd).subtype_mk _
    have hc := (toda_row_lift_semigroup_slab_continuous n W hW H g hg C hC).comp hclip
    -- The clipped and actual times agree throughout a neighborhood of the point.
    apply hc.continuousAt.congr_of_eventuallyEq
    filter_upwards [continuous_fst.continuousAt.eventually (eventually_lt_nhds hp)] with q hq
    change (∫ x, g x ∂P q.1 q.2) = ∫ x, g x ∂P (min q.1 H) q.2
    rw [min_eq_left hq.le]

/-- The occupation-integral identity in `toda_row_lift_joint_semigroup_dynkin`
and a continuous integrand give the usual derivative on positive times and the
right derivative at zero. -/
private theorem toda_row_lift_occupation_has_derivative (u h : ℝ≥0 → ℝ)
    (hh : Continuous h)
    (hid : ∀ t, u t - u 0 =
      ∫ s : Iic t, h s.1 ∂occupationTimeMeasure t) :
    (∀ t : ℝ, 0 < t → HasDerivAt (fun s : ℝ => u s.toNNReal) (h t.toNNReal) t) ∧
    HasDerivWithinAt (fun s : ℝ => u s.toNNReal) (h 0) (Ici 0) 0 := by
  let hreal : ℝ → ℝ := fun s => h s.toNNReal
  have hc : Continuous hreal := hh.comp continuous_real_toNNReal
  have hid' (t : ℝ) (ht : 0 ≤ t) :
      u t.toNNReal = u 0 + ∫ s : ℝ in 0..t, hreal s := by
    have he := (FeynmanKacRegularityAux.occupation_integral_eq_interval hreal hc t.toNNReal).2.2
    have hsub : (∫ s : Iic t.toNNReal, hreal (s.1 : ℝ) ∂occupationTimeMeasure t.toNNReal) =
        ∫ s : Iic t.toNNReal, h s.1 ∂occupationTimeMeasure t.toNNReal := by
      apply integral_congr_ae
      filter_upwards with s
      simp only [hreal, Real.toNNReal_coe]
    rw [hsub, Real.coe_toNNReal t ht] at he
    linarith [hid t.toNNReal]
  -- At positive times, the identity holds in a full neighborhood.
  constructor
  · intro t ht
    have hd := (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
      hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).const_add (u 0)
    apply hd.congr_of_eventuallyEq
    filter_upwards [eventually_gt_nhds ht] with s hs
    exact hid' s hs.le
  -- At zero, the identity holds on the nonnegative half-line.
  · have hd := (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 0)
      hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).const_add (u 0)
    have hd' := hd.hasDerivWithinAt (s := Ici (0 : ℝ))
    have heq : (fun s : ℝ => u s.toNNReal) =ᶠ[𝓝[Ici (0 : ℝ)] 0]
        (fun s : ℝ => u 0 + ∫ x : ℝ in 0..s, hreal x) := by
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact hid' s hs
    simpa only [hreal, Real.toNNReal_zero] using hd'.congr_of_eventuallyEq_of_mem heq (by simp only [mem_Ici, le_refl])

open Classical in
/-- For the joint kernel of `toda_row_lift_joint_semigroup_dynkin`, the time
 derivative of a smooth compact test is the expectation of its literal mixed
 generator, continuously in time and start, including the right derivative at zero. -/
theorem toda_row_lift_semigroup_time_derivative (n : ℕ)
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun u w => w u) W.toMeasure)
    (f : TodaState (n + 1) × TodaState n → ℝ)
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) :
    let ψ := Classical.choose (exists_finite_start_toda_row_lift_stopped_mesh n)
    let U := TodaState (n + 1)
    let V := TodaState n
    let P := Classical.choose (toda_row_lift_joint_semigroup_dynkin n W hW)
    let Dx := fun j : Fin (n + 2) => ((Pi.single j 1 : U), (0 : V))
    let Dy := fun i : Fin (n + 1) => ((0 : U), (Pi.single i 1 : V))
    let b := fun (p : U × V) (i : Fin (n + 1)) => Real.exp (p.1 i.succ - p.2 i)
    let d : U × V → U := fun p => (Fin.snoc (b p) 0 : U) - Fin.cons 0 (b p)
    let γ := fun (y : V) (i : Fin (n + 1)) => fderiv ℝ ψ y (Pi.single i 1) / ψ y
    let G := fun p : U × V =>
      (1 / 2 : ℝ) * ((∑ j, fderiv ℝ (fun q => fderiv ℝ f q (Dx j)) p (Dx j)) +
        ∑ i, fderiv ℝ (fun q => fderiv ℝ f q (Dy i)) p (Dy i)) +
      (∑ i, fderiv ℝ (fun q => fderiv ℝ f q (Dx i.castSucc)) p (Dy i)) +
      (∑ j, d p j * fderiv ℝ f p (Dx j)) +
      ∑ i, γ p.2 i * (fderiv ℝ f p (Dy i) + fderiv ℝ f p (Dx i.castSucc))
    Continuous (fun p : ℝ≥0 × (U × V) => ∫ x, G x ∂P p.1 p.2) ∧
    ∀ (T : ℝ≥0) (z : U × V),
      Integrable f (P T z) ∧
      (∀ u : Iic T, Integrable G (P u.1 z)) ∧
      Integrable (fun u : Iic T => ∫ x, G x ∂P u.1 z) (occupationTimeMeasure T) ∧
      (∫ x, f x ∂P T z) - f z =
        (∫ u : Iic T, ∫ x, G x ∂P u.1 z ∂occupationTimeMeasure T) ∧
      (∀ t : ℝ, 0 < t → HasDerivAt (fun s : ℝ => ∫ x, f x ∂P s.toNNReal z)
        (∫ x, G x ∂P t.toNNReal z) t) ∧
      HasDerivWithinAt (fun s : ℝ => ∫ x, f x ∂P s.toNNReal z)
        (∫ x, G x ∂P 0 z) (Ici 0) 0 := by
  classical
  intro ψ U V P Dx Dy b d γ G
  obtain ⟨hψ, hval, _⟩ := Classical.choose_spec (exists_finite_start_toda_row_lift_stopped_mesh n)
  -- The literal generator is continuous and bounded for a compact smooth test.
  have hGc : Continuous G :=
    toda_row_lift_generator_expression_continuous n ψ hψ (fun y => (hval y).2.1) f hf
  obtain ⟨B, C, hB, hC⟩ :=
    toda_row_lift_generator_expression_bounds n ψ hψ (fun y => (hval y).2.1) f hf hfc
  have hc := (toda_row_lift_semigroup_continuous n W hW G hGc C hC).2
  refine ⟨hc, ?_⟩
  intro T z
  -- Preserve all integrability and the exact Dynkin identity for the same kernel.
  have hs := Classical.choose_spec (toda_row_lift_joint_semigroup_dynkin n W hW)
  have hforward := hs.2.2.2.2 f hf hfc
  have hdata := hforward T z
  refine ⟨hdata.1, hdata.2.1, hdata.2.2.1, hdata.2.2.2, ?_⟩
  have hzero : P 0 = Kernel.id := hs.2.1
  have hu0 : (∫ x, f x ∂P 0 z) = f z := by
    rw [hzero, Kernel.id_apply, integral_dirac]
  have hcont : Continuous (fun t : ℝ≥0 => ∫ x, G x ∂P t z) :=
    hc.comp (continuous_id.prodMk continuous_const)
  have hid (t : ℝ≥0) : (∫ x, f x ∂P t z) - (∫ x, f x ∂P 0 z) =
      ∫ u : Iic t, ∫ x, G x ∂P u.1 z ∂occupationTimeMeasure t := by
    rw [hu0]
    exact (hforward t z).2.2.2
  -- The fundamental theorem applies on positive times and from the right at zero.
  exact toda_row_lift_occupation_has_derivative _ _ hcont hid

end PathLaws.Polymer.OCY
