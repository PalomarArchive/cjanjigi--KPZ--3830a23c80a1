module

public import PathLaws.Polymer.OCY.TodaRowLiftContinuity
public import PathLaws.Polymer.OCY.TodaRowLiftCompactStochastic
public import Mathlib.Topology.UniformSpace.Dini
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.MeasureTheory.Measure.RegularityCompacts
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace

@[expose] public section

/-! # Compact containment of finite-start Toda row-lift paths -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal ContDiff Topology

namespace PathLaws.Polymer.OCY

open RowLiftAux

/-- The actual joint path is continuous in the starting point, driver and time.
This uses the path map from `exists_toda_row_lift_path`, as in
`exists_finite_start_toda_row_lift_generator_continuous` and plan step 2. -/
theorem toda_row_lift_joint_path_continuous (n : ℕ) (t : ℝ≥0) :
    let U := TodaState (n + 1)
    let V := TodaState n
    let Ω := InputPaths n × C(ℝ≥0, ℝ)
    let S := fun (y : V) (v : InputPaths n) =>
      (⟨fun u => WithLp.toLp 2 (fun i => y i + v i (0 + u.1)),
        (PiLp.continuous_toLp 2 (fun _ : Fin (n + 1) => ℝ)).comp
          (continuous_pi fun i => continuous_const.add
            ((v i).continuous.comp (continuous_const.add continuous_subtype_val)))⟩ :
        C(Iic t, EuclideanSpace ℝ (Fin (n + 1))))
    let F := Classical.choose (exists_toda_row_lift_path n)
    Continuous (fun q : ((U × V) × Ω) × Iic t =>
      (F t q.1.1.1 (S q.1.1.2 q.1.2.1) (scalarArc 0 t q.1.2.2) q.2,
        fun i => S q.1.1.2 q.1.2.1 q.2 i)) := by
  classical
  intro U V Ω S F
  -- The shifted lower path and scalar arc vary continuously with the drivers.
  have hp : Continuous (fun q : (U × V) × Ω => S q.1.2 q.2.1) := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    apply (PiLp.continuous_toLp 2 (fun _ : Fin (n + 1) => ℝ)).comp
    apply continuous_pi
    intro i
    simp only [zero_add]
    exact (((continuous_apply i).comp continuous_fst.fst.snd).add
      (continuous_eval.comp (((continuous_apply i).comp continuous_fst.snd.fst).prodMk
        continuous_snd.subtype_val)))
  have hw : Continuous (scalarArc 0 t) := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact (continuous_eval.comp (continuous_fst.prodMk
      (continuous_const.add continuous_snd.subtype_val))).sub
        ((continuous_eval_const 0).comp continuous_fst)
  -- Evaluate the continuous lifted and lower paths at the varying time.
  have hf : Continuous (fun q : (U × V) × Ω =>
      F t q.1.1 (S q.1.2 q.2.1) (scalarArc 0 t q.2.2)) :=
    ((Classical.choose_spec (exists_toda_row_lift_path n)).1 t).comp
      (continuous_fst.fst.prodMk (hp.prodMk (hw.comp continuous_snd.snd)))
  apply Continuous.prodMk
  · exact continuous_eval.comp ((hf.comp continuous_fst).prodMk continuous_snd)
  · apply continuous_pi
    intro i
    exact (PiLp.continuous_apply 2 (fun _ : Fin (n + 1) => ℝ) i).comp
      (continuous_eval.comp ((hp.comp continuous_fst).prodMk continuous_snd))

/-- Escape from a compact set along the continuous path of
`toda_row_lift_joint_path_continuous` is measurable, as required by plan step 2. -/
theorem toda_row_lift_escape_measurable (n : ℕ) (t : ℝ≥0)
    (z : TodaState (n + 1) × TodaState n)
    (K : Set (TodaState (n + 1) × TodaState n)) (hK : IsCompact K) :
    let S := fun (y : TodaState n) (v : InputPaths n) =>
      (⟨fun u => WithLp.toLp 2 (fun i => y i + v i (0 + u.1)),
        (PiLp.continuous_toLp 2 (fun _ : Fin (n + 1) => ℝ)).comp
          (continuous_pi fun i => continuous_const.add
            ((v i).continuous.comp (continuous_const.add continuous_subtype_val)))⟩ :
        C(Iic t, EuclideanSpace ℝ (Fin (n + 1))))
    let F := Classical.choose (exists_toda_row_lift_path n)
    MeasurableSet {a : InputPaths n × C(ℝ≥0, ℝ) | ∃ u : Iic t,
      (F t z.1 (S z.2 a.1) (scalarArc 0 t a.2) u,
        fun i => S z.2 a.1 u i) ∉ K} := by
  classical
  intro S F
  -- The bad pairs form an open set in driver and time.
  have hc : Continuous (fun p : (InputPaths n × C(ℝ≥0, ℝ)) × Iic t =>
      (F t z.1 (S z.2 p.1.1) (scalarArc 0 t p.1.2) p.2,
        fun i => S z.2 p.1.1 p.2 i)) :=
    (toda_row_lift_joint_path_continuous n t).comp
      ((continuous_const.prodMk continuous_fst).prodMk continuous_snd)
  have ho : IsOpen {p : (InputPaths n × C(ℝ≥0, ℝ)) × Iic t |
      (F t z.1 (S z.2 p.1.1) (scalarArc 0 t p.1.2) p.2,
        fun i => S z.2 p.1.1 p.2 i) ∉ K} :=
    hK.isClosed.isOpen_compl.preimage hc
  -- Projection of an open set is open.
  have heq : {a : InputPaths n × C(ℝ≥0, ℝ) | ∃ u : Iic t,
      (F t z.1 (S z.2 a.1) (scalarArc 0 t a.2) u,
        fun i => S z.2 a.1 u i) ∉ K} = Prod.fst ''
      {p : (InputPaths n × C(ℝ≥0, ℝ)) × Iic t |
        (F t z.1 (S z.2 p.1.1) (scalarArc 0 t p.1.2) p.2,
          fun i => S z.2 p.1.1 p.2 i) ∉ K} := by
    ext a
    constructor
    · rintro ⟨u, hu⟩
      exact ⟨(a, u), hu, rfl⟩
    · rintro ⟨⟨b, u⟩, hu, hb⟩
      cases hb
      exact ⟨u, hu⟩
  rw [heq]
  exact (isOpenMap_fst _ ho).measurableSet

/-- A bounded truncation of a jointly continuous density has integrable and
continuous cutoff expectations, for use with
`toda_row_lift_density_joint_continuous` in plan step 2. -/
theorem truncated_integral_continuous {A Ω : Type*}
    [TopologicalSpace A] [FirstCountableTopology A] [TopologicalSpace Ω] [MeasurableSpace Ω]
    [OpensMeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (r : A × Ω → ℝ) (hr : Continuous r) (B : ℝ) (hB : 0 ≤ B)
    (f : Ω → ℝ) (hf : Continuous f) (hf₀ : ∀ v, 0 ≤ f v)
    (hf₁ : ∀ v, f v ≤ 1) :
    (∀ q, Integrable (fun v => min (max (r (q, v)) 0) B * f v) μ) ∧
    Continuous (fun q => ∫ v, min (max (r (q, v)) 0) B * f v ∂μ) := by
  -- Truncation and the cutoff give a single integrable constant bound.
  have hG : Continuous (fun p : A × Ω => min (max (r p) 0) B * f p.2) :=
    ((hr.max continuous_const).min continuous_const).mul (hf.comp continuous_snd)
  have hb (q : A) (v : Ω) : ‖min (max (r (q, v)) 0) B * f v‖ ≤ B := by
    have ha : 0 ≤ min (max (r (q, v)) 0) B := le_min (le_max_right _ _) hB
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ha (hf₀ v))]
    calc
      min (max (r (q, v)) 0) B * f v ≤ min (max (r (q, v)) 0) B * 1 :=
        mul_le_mul_of_nonneg_left (hf₁ v) ha
      _ ≤ B := by simpa only [mul_one] using min_le_right (max (r (q, v)) 0) B
  have hmeas (q : A) :
      AEStronglyMeasurable (fun v => min (max (r (q, v)) 0) B * f v) μ :=
    (hG.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  refine ⟨fun q => (integrable_const B).mono' (hmeas q) (ae_of_all _ (hb q)), ?_⟩
  -- Dominated convergence applies uniformly in the parameter.
  apply continuous_iff_continuousAt.mpr
  intro q
  apply continuousAt_of_dominated (bound := fun _ => B)
  · exact Filter.Eventually.of_forall hmeas
  · exact Filter.Eventually.of_forall fun q => ae_of_all _ (hb q)
  · exact integrable_const B
  · exact ae_of_all _ fun v =>
      (hG.comp (continuous_id.prodMk continuous_const)).continuousAt


/-- A continuous family of normalized nonnegative densities has uniformly
large truncated mass on compact parameter sets. This is the truncation step
for `toda_row_lift_density_joint_continuous` in plan step 2. -/
theorem compact_uniform_truncated_mass {A Ω : Type*}
    [TopologicalSpace A] [FirstCountableTopology A] [TopologicalSpace Ω]
    [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (r : A × Ω → ℝ) (hr : Continuous r)
    (hr₀ : ∀ q v, 0 ≤ r (q, v))
    (hi : ∀ q, Integrable (fun v => r (q, v)) μ)
    (hn : ∀ q, ∫ v, r (q, v) ∂μ = 1)
    (D : Set A) (hD : IsCompact D) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, (∀ q, Integrable (fun v => min (r (q, v)) (N : ℝ)) μ) ∧
      ∀ q ∈ D, 1 - ε < ∫ v, min (r (q, v)) (N : ℝ) ∂μ := by
  classical
  let F : ℕ → A → ℝ := fun N q => ∫ v, min (r (q, v)) (N : ℝ) ∂μ
  -- Each truncation has an integrable bound and varies continuously.
  have hF (N : ℕ) : (∀ q, Integrable (fun v => min (r (q, v)) (N : ℝ)) μ) ∧
      Continuous (F N) := by
    have h := truncated_integral_continuous μ r hr (N : ℝ) (Nat.cast_nonneg N)
      (fun _ => 1) continuous_const (fun _ => zero_le_one) (fun _ => le_rfl)
    simpa only [max_eq_left (hr₀ _ _), mul_one] using h
  -- Monotone truncations converge pointwise to the normalized integral.
  have hm (q : A) : Monotone (fun N => F N q) := by
    intro i j hij
    apply integral_mono ((hF i).1 q) ((hF j).1 q)
    exact fun v => min_le_min_left _ (Nat.cast_le.mpr hij)
  have ht (q : A) : Tendsto (fun N => F N q) atTop (𝓝 1) := by
    have hc : Tendsto (fun N : ℕ => ∫ v, min (r (q, v)) (N : ℝ) ∂μ)
        atTop (𝓝 (∫ v, r (q, v) ∂μ)) := by
      apply tendsto_integral_of_dominated_convergence (fun v => r (q, v))
      · exact fun N => ((hF N).1 q).aestronglyMeasurable
      · exact hi q
      · intro N
        exact ae_of_all _ fun v => by
          rw [Real.norm_eq_abs, abs_of_nonneg (le_min (hr₀ q v) (Nat.cast_nonneg N))]
          exact min_le_left _ _
      · apply ae_of_all
        intro v
        apply tendsto_const_nhds.congr'
        filter_upwards [(tendsto_natCast_atTop_atTop : Tendsto (fun N : ℕ => (N : ℝ))
          atTop atTop).eventually (eventually_ge_atTop (r (q, v)))] with N hN
        exact (min_eq_left hN).symm
    simpa only [hn q] using hc
  -- Compactness upgrades pointwise convergence to uniform convergence.
  have hu : TendstoUniformlyOn F (fun _ => (1 : ℝ)) atTop D :=
    Monotone.tendstoUniformlyOn_of_forall_tendsto hD
      (fun N => (hF N).2.continuousOn) (fun q _ => hm q)
      continuousOn_const (fun q _ => ht q)
  obtain ⟨N, hN⟩ := (Metric.tendstoUniformlyOn_iff.mp hu ε hε).exists
  refine ⟨N, (hF N).1, fun q hq => ?_⟩
  have h := hN q hq
  rw [Real.dist_eq] at h
  have := (abs_lt.mp h).2
  dsimp [F] at this
  linarith

/-- The literal product driver density is integrable and normalized, by
`exists_finite_start_toda_row_lift_transition` and uniqueness in
`existsUnique_whittaker_value`, as required by plan step 2. -/
theorem toda_row_lift_driver_density_normalized (n : ℕ)
    (ψ : TodaState n → ℝ) (hψ : ∀ y, whittaker_value n y (ψ y))
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun u w => w u) W.toMeasure) (t : ℝ≥0) :
    let Ω := InputPaths n × C(ℝ≥0, ℝ)
    let μ := (brownianInputLaw n W).prod W.toMeasure
    let R := fun (z : TodaState (n + 1) × TodaState n) (a : Ω) =>
      Real.exp (-(∫ r : ℝ in 0..(t : ℝ), ∑ i : Fin n,
        Real.exp ((z.2 i.succ + a.1 i.succ r.toNNReal) -
          (z.2 i.castSucc + a.1 i.castSucc r.toNNReal)))) *
        ψ (fun i => z.2 i + a.1 i t) / ψ z.2
    ∀ z, Integrable (R z) μ ∧ (∫ a, R z a ∂μ) = 1 := by
  classical
  intro Ω μ R
  -- Uniqueness identifies the accepted transition's witness with the given one.
  obtain ⟨Ψ, _, hΨ, htransition⟩ := exists_finite_start_toda_row_lift_transition n
  have heq : Ψ = ψ := funext fun y =>
    (existsUnique_whittaker_value n y).unique (hΨ y) (hψ y)
  subst Ψ
  have hcert := (htransition W hW).1
  let r := fun (y : TodaState n) (v : InputPaths n) =>
    Real.exp (-(∫ s : ℝ in 0..(t : ℝ), ∑ i : Fin n,
      Real.exp ((y i.succ + v i.succ s.toNNReal) -
        (y i.castSucc + v i.castSucc s.toNNReal)))) *
      ψ (fun i => y i + v i t) / ψ y
  -- Product integration retains normalization under the independent scalar law.
  have hi (z : TodaState (n + 1) × TodaState n) : Integrable (R z) μ :=
    ((hcert z.2 t).2.2.1).comp_fst W.toMeasure
  have hn (z : TodaState (n + 1) × TodaState n) : ∫ a, R z a ∂μ = 1 := by
    change (∫ a, r z.2 a.1 ∂(brownianInputLaw n W).prod W.toMeasure) = 1
    rw [integral_fun_fst]
    simpa only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul] using (hcert z.2 t).2.2.2
  exact fun z => ⟨hi z, hn z⟩

/-- The literal Toda driver density has uniformly large truncated mass on compact
sets of joint starts. Normalization comes from
`exists_finite_start_toda_row_lift_transition`, identified for arbitrary witnesses
by `existsUnique_whittaker_value`; continuity is
`toda_row_lift_density_joint_continuous`. This is plan step 2's density truncation. -/
theorem toda_row_lift_compact_uniform_truncated_mass (n : ℕ)
    (ψ : TodaState n → ℝ) (hψ : ∀ y, whittaker_value n y (ψ y))
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun u w => w u) W.toMeasure) (t : ℝ≥0)
    (D : Set (TodaState (n + 1) × TodaState n)) (hD : IsCompact D)
    (ε : ℝ) (hε : 0 < ε) :
    let Ω := InputPaths n × C(ℝ≥0, ℝ)
    let μ := (brownianInputLaw n W).prod W.toMeasure
    let R := fun (z : TodaState (n + 1) × TodaState n) (a : Ω) =>
      Real.exp (-(∫ r : ℝ in 0..(t : ℝ), ∑ i : Fin n,
        Real.exp ((z.2 i.succ + a.1 i.succ r.toNNReal) -
          (z.2 i.castSucc + a.1 i.castSucc r.toNNReal)))) *
        ψ (fun i => z.2 i + a.1 i t) / ψ z.2
    (∀ z, Integrable (R z) μ ∧ (∫ a, R z a ∂μ) = 1) ∧
    ∃ N : ℕ, (∀ z, Integrable (fun a => min (R z a) (N : ℝ)) μ) ∧
      ∀ z ∈ D, 1 - ε < ∫ a, min (R z a) (N : ℝ) ∂μ := by
  -- Use the accepted normalization for the arbitrary supplied witness.
  intro Ω μ R
  have hn : ∀ z, Integrable (R z) μ ∧ (∫ a, R z a ∂μ) = 1 :=
    toda_row_lift_driver_density_normalized n ψ hψ W hW t
  -- Joint continuity supplies the compact-uniform truncation theorem's input.
  have hp : Continuous (fun q :
      (TodaState (n + 1) × TodaState n) × Ω => (q.1.2, (t, q.2.1))) :=
    continuous_fst.snd.prodMk (continuous_const.prodMk continuous_snd.fst)
  have hc := (toda_row_lift_density_joint_continuous n ψ hψ).comp hp
  dsimp only [Function.comp_def] at hc
  change Continuous (fun q :
    (TodaState (n + 1) × TodaState n) × Ω => R q.1 q.2) at hc
  have hpos (z : TodaState (n + 1) × TodaState n) (a : Ω) : 0 ≤ R z a :=
    div_nonneg (mul_nonneg (Real.exp_pos _).le (hψ _).2.1.le) (hψ _).2.1.le
  refine ⟨hn, ?_⟩
  apply compact_uniform_truncated_mass μ (fun q => R q.1 q.2) hc hpos
    (fun z => (hn z).1) (fun z => (hn z).2) D hD ε hε

/-- The compact-uniform density truncation of `compact_uniform_truncated_mass`
puts uniformly small mass outside one compact driver set, using inner regularity
of the base law. This is the driver localization in plan step 2. -/
theorem compact_uniform_density_tail {A Ω : Type*}
    [TopologicalSpace A] [FirstCountableTopology A] [TopologicalSpace Ω]
    [MeasurableSpace Ω] [OpensMeasurableSpace Ω] [T2Space Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] [Measure.InnerRegularCompactLTTop μ]
    (r : A × Ω → ℝ) (hr : Continuous r) (hr₀ : ∀ q v, 0 ≤ r (q, v))
    (hi : ∀ q, Integrable (fun v => r (q, v)) μ)
    (hn : ∀ q, ∫ v, r (q, v) ∂μ = 1)
    (D : Set A) (hD : IsCompact D) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : Set Ω, IsCompact C ∧
      ∀ q ∈ D, IntegrableOn (fun v => r (q, v)) Cᶜ μ ∧
        (∫ v in Cᶜ, r (q, v) ∂μ) < ε := by
  -- First discard a uniformly small part of the density by truncation.
  obtain ⟨N, hiN, hN⟩ := compact_uniform_truncated_mass μ r hr hr₀ hi hn D hD
    (ε / 2) (half_pos hε)
  let δ : ℝ := ε / (2 * ((N : ℝ) + 1))
  have hδ : 0 < δ := div_pos hε (by positivity)
  -- Inner regularity captures the bounded density on one compact driver set.
  obtain ⟨C, _, hC, hμC⟩ := MeasurableSet.univ.exists_isCompact_sdiff_lt
    (μ := μ) (measure_ne_top μ univ) (ENNReal.ofReal_ne_zero_iff.mpr hδ)
  have htail : μ.real Cᶜ < δ := by
    rw [← compl_eq_univ_sdiff] at hμC
    exact (ENNReal.toReal_lt_toReal (measure_ne_top μ Cᶜ) ENNReal.ofReal_ne_top).mpr hμC
      |>.trans_eq (ENNReal.toReal_ofReal hδ.le)
  refine ⟨C, hC, fun q hq => ⟨(hi q).integrableOn, ?_⟩⟩
  let f : Ω → ℝ := fun v => min (r (q, v)) (N : ℝ)
  have hfi : Integrable f μ := hiN q
  have hd : Integrable (fun v => r (q, v) - f v) μ := (hi q).sub hfi
  -- The nonnegative discarded density is bounded by its total missing mass.
  have hd₀ : 0 ≤ᵐ[μ] (fun v => r (q, v) - f v) :=
    ae_of_all _ fun v => sub_nonneg.mpr (min_le_left _ _)
  have hb := setIntegral_le_integral (s := Cᶜ) hd hd₀
  have hfb : (∫ v in Cᶜ, f v ∂μ) ≤ μ.real Cᶜ * (N : ℝ) := by
    calc
      (∫ v in Cᶜ, f v ∂μ) ≤ ∫ _ in Cᶜ, (N : ℝ) ∂μ :=
        integral_mono hfi.integrableOn (integrable_const _) (fun v => min_le_right _ _)
      _ = μ.real Cᶜ * (N : ℝ) := by rw [setIntegral_const, smul_eq_mul]
  have hid : (∫ v, r (q, v) - f v ∂μ) = 1 - ∫ v, f v ∂μ := by
    rw [integral_sub (hi q) hfi, hn q]
  have hsplit : (∫ v in Cᶜ, r (q, v) ∂μ) =
      (∫ v in Cᶜ, r (q, v) - f v ∂μ) + ∫ v in Cᶜ, f v ∂μ := by
    rw [← integral_add hd.integrableOn hfi.integrableOn]
    congr 1
    funext v
    exact (sub_add_cancel _ _).symm
  have hsmall : μ.real Cᶜ * (N : ℝ) < ε / 2 := by
    have hmul := mul_lt_mul_of_pos_right htail (show 0 < (N : ℝ) + 1 by positivity)
    have heq : δ * ((N : ℝ) + 1) = ε / 2 := by dsimp [δ]; field_simp
    have hle : μ.real Cᶜ * (N : ℝ) ≤ μ.real Cᶜ * ((N : ℝ) + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (measureReal_nonneg)
    exact hle.trans_lt (hmul.trans_eq heq)
  rw [hsplit]
  rw [hid] at hb
  have hmass := hN q hq
  change 1 - ε / 2 < ∫ v, f v ∂μ at hmass
  linarith only [hb, hfb, hsmall, hmass]

/-- The actual full-horizon joint Toda row-lift paths satisfy compact containment
uniformly on compact sets of starts. The literal driver law is that of
`exists_finite_start_toda_row_lift_transition`; path continuity and density
continuity are supplied by `exists_toda_row_lift_path` and
`toda_row_lift_density_joint_continuous`. This proves the containment part of
plan step 2. -/
theorem toda_row_lift_compact_containment (n : ℕ)
    (ψ : TodaState n → ℝ) (hψ : ∀ y, whittaker_value n y (ψ y))
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun u w => w u) W.toMeasure) (t : ℝ≥0) :
    let U := TodaState (n + 1)
    let V := TodaState n
    let Ω := InputPaths n × C(ℝ≥0, ℝ)
    let F := Classical.choose (exists_toda_row_lift_path n)
    let S := fun (s t : ℝ≥0) (y : V) (v : InputPaths n) =>
      (⟨fun u => WithLp.toLp 2 (fun i => y i + v i (s + u.1)),
        (PiLp.continuous_toLp 2 (fun _ : Fin (n + 1) => ℝ)).comp
          (continuous_pi fun i => continuous_const.add
            ((v i).continuous.comp (continuous_const.add continuous_subtype_val)))⟩ :
        C(Iic t, EuclideanSpace ℝ (Fin (n + 1))))
    let R := fun (t : ℝ≥0) (y : V) (v : InputPaths n) =>
      Real.exp (-(∫ r : ℝ in 0..(t : ℝ), ∑ i : Fin n,
        Real.exp ((y i.succ + v i.succ r.toNNReal) -
          (y i.castSucc + v i.castSucc r.toNNReal)))) *
        ψ (fun i => y i + v i t) / ψ y
    let M := fun (t : ℝ≥0) (z : U × V) =>
      ((brownianInputLaw n W).withDensity
        (fun v => ENNReal.ofReal (R t z.2 v))).prod W.toMeasure
    let X := fun (z : U × V) (a : Ω) (u : Iic t) =>
      (F t z.1 (S 0 t z.2 a.1) (scalarArc 0 t a.2) u,
        fun i => S 0 t z.2 a.1 u i)
    ∀ D : Set (U × V), IsCompact D → ∀ ε : ℝ, 0 < ε →
      ∃ K : Set (U × V), IsCompact K ∧
        ∀ z ∈ D, (M t z).real {a | ∃ u : Iic t, X z a u ∉ K} < ε := by
  classical
  intro U V Ω F S R M X D hD ε hε
  let μ := (brownianInputLaw n W).prod W.toMeasure
  let r : (U × V) × Ω → ℝ := fun q => R t q.1.2 q.2.1
  -- Normalization and continuity control density tails on compact starts.
  have hn : ∀ z, Integrable (fun a => r (z, a)) μ ∧
      (∫ a, r (z, a) ∂μ) = 1 :=
    toda_row_lift_driver_density_normalized n ψ hψ W hW t
  have hp : Continuous (fun q : (U × V) × Ω => (q.1.2, (t, q.2.1))) :=
    continuous_fst.snd.prodMk (continuous_const.prodMk continuous_snd.fst)
  have hr := (toda_row_lift_density_joint_continuous n ψ hψ).comp hp
  dsimp only [Function.comp_def] at hr
  change Continuous r at hr
  have hr₀ (z : U × V) (a : Ω) : 0 ≤ r (z, a) :=
    div_nonneg (mul_nonneg (Real.exp_pos _).le (hψ _).2.1.le) (hψ _).2.1.le
  let : Measure.InnerRegularCompactLTTop μ :=
    instInnerRegularCompactLTTopOfIsCompletelyPseudoMetrizableSpace μ
  obtain ⟨C, hC, htail⟩ := compact_uniform_density_tail μ r hr hr₀
    (fun z => (hn z).1) (fun z => (hn z).2) D hD ε hε
  -- The continuous image of starts, good drivers and the whole horizon is compact.
  have hX : Continuous (fun q : ((U × V) × Ω) × Iic t => X q.1.1 q.1.2 q.2) :=
    toda_row_lift_joint_path_continuous n t
  let K : Set (U × V) := (fun q : ((U × V) × Ω) × Iic t => X q.1.1 q.1.2 q.2) ''
    ((D ×ˢ C) ×ˢ univ)
  have hK : IsCompact K := ((hD.prod hC).prod isCompact_univ).image hX
  refine ⟨K, hK, fun z hz => ?_⟩
  let B : Set Ω := {a | ∃ u : Iic t, X z a u ∉ K}
  have hB : MeasurableSet B := toda_row_lift_escape_measurable n t z K hK
  have hBC : B ⊆ Cᶜ := by
    rintro a ⟨u, hu⟩ ha
    exact hu ⟨((z, a), u), ⟨⟨hz, ha⟩, mem_univ _⟩, rfl⟩
  -- Transport the literal product law to a density over the fixed base law.
  have hm : Measurable (fun v => R t z.2 v) := by
    have hmap : Continuous (fun v : InputPaths n => (z, (v, (0 : C(ℝ≥0, ℝ))))) :=
      continuous_const.prodMk (continuous_id.prodMk continuous_const)
    have hc := hr.comp hmap
    exact hc.measurable
  have hM : M t z = μ.withDensity (fun a => ENNReal.ofReal (r (z, a))) := by
    exact prod_withDensity_left hm.ennreal_ofReal
  have heq : (M t z).real B = ∫ a in B, r (z, a) ∂μ := by
    rw [hM, Measure.real, withDensity_apply _ hB,
      ← ofReal_integral_eq_lintegral_ofReal (hn z).1.integrableOn
        (ae_of_all _ fun a => hr₀ z a), ENNReal.toReal_ofReal]
    exact integral_nonneg (fun a => hr₀ z a)
  -- Every escaping driver is outside the good compact set.
  rw [heq]
  exact (setIntegral_mono_set (hn z).1.integrableOn
    (ae_of_all _ fun a => hr₀ z a) (ae_of_all _ hBC)).trans_lt (htail z hz).2

end PathLaws.Polymer.OCY
