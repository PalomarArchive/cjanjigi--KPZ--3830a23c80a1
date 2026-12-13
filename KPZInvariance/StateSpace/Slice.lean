module

public import KPZInvariance.Setting
public import GreensCDRP.Topology.Provider.CICMTopologyPolish
public import GreensCDRP.Topology.CICM.Coordinates
public import GreensCDRP.Topology.CICM.Basic
public import GreensCDRP.InitialConditions.Provider.Preservation
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import KPZInvariance.Frozen.BI.K17bSlice.IsNormalizedBrownianSuperpositionProfile
public import KPZInvariance.Frozen.BI.K17bSlice.IsBrownianSuperpositionProfile
public import KPZInvariance.Frozen.BI.K17bSlice.CicmSliceInclusion
public import KPZInvariance.Frozen.BI.K17bSlice.InstBorelSpaceCicmSlice
public import KPZInvariance.Frozen.BI.K17bSlice.InstMeasurableSpaceCicmSlice
public import KPZInvariance.Frozen.BI.K17bSlice.InstTopologicalSpaceCicmSlice
public import KPZInvariance.Frozen.BI.K17bSlice.CicmSlice

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace KPZInvariance

/-- The exponential Brownian-profile map is continuous in the compact-open
topology; [BI-7.3]. -/
theorem continuous_initialProfile (lam : ℝ) :
    Continuous (fun B : C(ℝ, ℝ) => initialProfile B lam) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : C(ℝ, ℝ) × ℝ => Real.exp (p.1 p.2 + lam * p.2))
  exact (continuous_eval.add (continuous_const.mul continuous_snd)).rexp

/-- The Brownian initial profile belongs almost surely to `𝒮`; [BI-7.3].
The pinning and Gaussian-weighted integrability come from [BI-2.2]. -/
theorem initialProfile_ae_mem_cicmSlice_provider {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (S : Setting P) (lam : ℝ) :
    ∀ᵐ ω ∂P, ∃ u : CicmSlice, cicmSliceInclusion u = initialProfile (S.B ω) lam := by
  -- Input admissibility supplies pinning and every weighted integral.
  filter_upwards [initialProfile_ae_admissible_provider P S lam] with ω hω
  exact ⟨⟨⟨_, hω.2.2.1⟩, hω.1⟩, rfl⟩

/-- Evaluation at zero makes the normalized slice closed in the accepted
CICM topology; [BI-7.3]. -/
theorem isClosed_cicmSlice_provider :
    @IsClosed ↥GreensCDRP.cicm GreensCDRP.cicmTopology {u | u.1 0 = 1} := by
  let : TopologicalSpace ↥GreensCDRP.cicm := GreensCDRP.cicmTopology
  -- The topology controls compact-open profiles, hence evaluation at zero.
  have hc : Continuous (fun f : ↥GreensCDRP.cicm =>
      (⟨f.1, f.2.1⟩ : C(ℝ, ℝ))) :=
    continuous_iff_le_induced.mpr GreensCDRP.cicmTopology_le_induced_val
  exact isClosed_eq ((continuous_eval_const 0).comp hc) continuous_const

/-- The inclusion of the normalized slice into compact-open continuous
profiles is continuous and injective; [BI-7.3]. -/
theorem continuous_injective_cicmSliceInclusion_provider :
    Continuous cicmSliceInclusion ∧ Function.Injective cicmSliceInclusion := by
  let : TopologicalSpace ↥GreensCDRP.cicm := GreensCDRP.cicmTopology
  have hc : Continuous (fun f : ↥GreensCDRP.cicm =>
      (⟨f.1, f.2.1⟩ : C(ℝ, ℝ))) :=
    continuous_iff_le_induced.mpr GreensCDRP.cicmTopology_le_induced_val
  refine ⟨hc.comp continuous_induced_dom, ?_⟩
  intro u v h
  apply Subtype.ext
  apply Subtype.ext
  exact congrArg (fun f : C(ℝ, ℝ) => (f : ℝ → ℝ)) h

/-- The normalized slice is Polish in its explicitly installed topology;
[BI-7.3], using accepted CICM Polishness and closedness of the slice. -/
theorem polishSpace_cicmSlice_provider : PolishSpace CicmSlice := by
  let : TopologicalSpace ↥GreensCDRP.cicm := GreensCDRP.cicmTopology
  let : PolishSpace ↥GreensCDRP.cicm := GreensCDRP.Provider.cicm_topology_polish.2
  exact isClosed_cicmSlice_provider.polishSpace

/-- The inclusion of `𝒮` into compact-open continuous profiles is a Borel
embedding; [BI-7.3]. This supplies the stronger state-space measurability
needed for K17c and K18a without asserting stronger-topology convergence. -/
theorem measurableEmbedding_cicmSliceInclusion_provider :
    MeasurableEmbedding cicmSliceInclusion := by
  let := polishSpace_cicmSlice_provider
  exact continuous_injective_cicmSliceInclusion_provider.1.measurableEmbedding
    continuous_injective_cicmSliceInclusion_provider.2

/-- The constant profile `1` belongs to the normalized slice; [BI-7.3].
It is the permitted value for measurable versions on exceptional samples. -/
theorem exists_one_cicmSlice_provider :
    ∃ u : CicmSlice, cicmSliceInclusion u = (1 : C(ℝ, ℝ)) := by
  have hc : (fun _ : ℝ => (1 : ℝ)) ∈ GreensCDRP.cicm := by
    refine ⟨continuous_const, fun _ => zero_lt_one, ?_⟩
    intro a ha
    have hi := integrable_exp_neg_mul_sq ha
    simpa only [mul_one, neg_mul] using hi.lintegral_lt_top
  exact ⟨⟨⟨_, hc⟩, rfl⟩, rfl⟩

/-- The slice inclusion admits a measurable retraction, equal to the constant
profile `1` outside its range; the version construction in [BI-7.3]. -/
theorem exists_measurable_cicmSlice_retraction :
    ∃ r : C(ℝ, ℝ) → CicmSlice, Measurable r ∧
      (∀ u : CicmSlice, r (cicmSliceInclusion u) = u) ∧
      ∀ f : C(ℝ, ℝ), f ∉ Set.range cicmSliceInclusion →
        cicmSliceInclusion (r f) = 1 := by
  classical
  obtain ⟨one, hone⟩ := exists_one_cicmSlice_provider
  let r := Function.extend cicmSliceInclusion id (fun _ => one)
  have he := measurableEmbedding_cicmSliceInclusion_provider
  refine ⟨r, he.measurable_extend measurable_id measurable_const, ?_, ?_⟩
  · intro u
    exact he.injective.extend_apply _ _ u
  · intro f hf
    change cicmSliceInclusion (Function.extend cicmSliceInclusion id (fun _ => one) f) = 1
    rw [Function.extend_apply' _ _ _ hf]
    exact hone

/-- The unit-temperature Brownian-data superposition and its normalized
profile are in CICM and `𝒮`, respectively; [BI-7.3]. Preservation is applied
on its common event for all admissible input measures. Every real integral
is guarded by integrability, and the normalizing integral is strictly positive. -/
theorem brownian_normalized_superposition_ae_mem_cicmSlice_provider
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete]
    (S : Setting P) (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P S.W Z)
    (lam s t : ℝ) (hst : s < t) :
    ∀ᵐ ω ∂P, ∃ V : ↥GreensCDRP.cicm,
      IsBrownianSuperpositionProfile (Z ω) (S.B ω) lam s t hst V.1 ∧
      ∃ u : CicmSlice,
        IsNormalizedBrownianSuperpositionProfile (Z ω) (S.B ω) lam s t hst
          (cicmSliceInclusion u) := by
  -- Intersect input admissibility, guarded continuity and common preservation.
  filter_upwards [initialProfile_ae_admissible_provider P S lam,
    brownian_superposition_ae_provider P S Z hZ lam s,
    GreensCDRP.Provider.superposition_withDensity_mem_icm Ω P S.W S.white_noise Z hZ]
    with ω hi ho hp
  let v : ℝ → ℝ := fun x => ∫ y,
    GreensCDRP.greenFunction (Z ω) 1 s y t x hst * initialProfile (S.B ω) lam y
  have hvpos : ∀ x, 0 < v x := fun x => (ho t hst).1 x |>.2.1
  have hguard : ∀ x : ℝ,
      Integrable (fun y => GreensCDRP.greenFunction (Z ω) 1 s y t x hst *
        initialProfile (S.B ω) lam y) (volume : Measure ℝ) ∧ 0 < v x :=
    fun x => ⟨((ho t hst).1 x).1, hvpos x⟩
  have hm := (hp _ _ hi.2.2.2.1 hi.2.2.2.1 s t 1 hst).1
  have he : (fun x => GreensCDRP.superposition (Z ω) 1 s t x hst
      (GreensCDRP.initialDensityMeasure (initialProfile (S.B ω) lam))) =
      fun x => ENNReal.ofReal (v x) := by
    funext x
    exact ((ho t hst).1 x).2.2.2.symm
  rw [he] at hm
  -- Transfer the preserved measure's Gaussian integrals back to its density.
  have hvc : v ∈ GreensCDRP.cicm := by
    refine ⟨(ho t hst).2, hvpos, ?_⟩
    intro a ha
    have hw := hm.2 a ha
    rw [lintegral_withDensity_eq_lintegral_mul _
      (ho t hst).2.measurable.ennreal_ofReal (by fun_prop)] at hw
    convert hw using 1
    apply lintegral_congr
    intro x
    change ENNReal.ofReal (Real.exp (-(a * x ^ 2)) * v x) =
      ENNReal.ofReal (v x) * ENNReal.ofReal (Real.exp (-(a * x ^ 2)))
    rw [← ENNReal.ofReal_mul (hvpos x).le, mul_comm]
  -- A positive constant division preserves each weighted integral.
  have huc : (fun x => v x / v 0) ∈ GreensCDRP.cicm := by
    refine ⟨(ho t hst).2.div_const _, fun x => div_pos (hvpos x) (hvpos 0), ?_⟩
    intro a ha
    have hint := (GreensCDRP.integrable_cicm ⟨v, hvc⟩ ha).div_const (v 0)
    have heq : (fun x => Real.exp (-(a * x ^ 2)) * (v x / v 0)) =
        (fun x => (Real.exp (-(a * x ^ 2)) * v x) / v 0) := by
      funext x
      ring
    have hi : Integrable (fun x => Real.exp (-(a * x ^ 2)) * (v x / v 0)) :=
      heq.symm ▸ hint
    exact hi.lintegral_lt_top
  exact ⟨⟨v, hvc⟩, ⟨hguard, fun _ => rfl⟩,
    ⟨⟨fun x => v x / v 0, huc⟩, div_self (hvpos 0).ne'⟩,
    ⟨hguard, fun _ => rfl⟩⟩

/-- For deterministic `s < t` and drift `λ`, the Brownian input and the
normalized output admit measurable `𝒮`-valued versions; [BI-7.3]. One event
gives the input identity, every integral guard and all output evaluations.
The marginal-law equality is reserved for K17c. -/
theorem exists_brownian_cicmSlice_versions_provider {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete]
    (S : Setting P) (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P S.W Z)
    (lam s t : ℝ) (hst : s < t) :
    ∃ F U : Ω → CicmSlice, Measurable F ∧ Measurable U ∧
      ∀ᵐ ω ∂P,
        cicmSliceInclusion (F ω) = initialProfile (S.B ω) lam ∧
        IsNormalizedBrownianSuperpositionProfile (Z ω) (S.B ω) lam s t hst
          (cicmSliceInclusion (U ω)) := by
  classical
  -- Use the shared inverse, with profile 1 outside the slice range.
  obtain ⟨r, hr, hrid, _⟩ := exists_measurable_cicmSlice_retraction
  obtain ⟨V, hVm, hV⟩ := exists_brownian_superposition_continuous_provider P S Z hZ lam s
  let f : Ω → C(ℝ, ℝ) := fun ω =>
    ⟨fun x => V ω (⟨s, le_rfl⟩, x),
      (V ω).continuous.comp (continuous_const.prodMk continuous_id)⟩
  let v : Ω → C(ℝ, ℝ) := fun ω =>
    ⟨fun x => V ω (⟨t, hst.le⟩, x),
      (V ω).continuous.comp (continuous_const.prodMk continuous_id)⟩
  have hfm : Measurable f := ContinuousMap.measurable_iff_eval.mpr
    (fun x => (ContinuousMap.measurable_eval ((⟨s, le_rfl⟩ : Set.Ici s), x)).comp hVm)
  have hvm : Measurable v := ContinuousMap.measurable_iff_eval.mpr
    (fun x => (ContinuousMap.measurable_eval ((⟨t, hst.le⟩ : Set.Ici s), x)).comp hVm)
  -- Guard the normalization; use the constant profile on its exceptional set.
  let u : Ω → C(ℝ, ℝ) := fun ω => if 0 < v ω 0 then
    ⟨fun x => v ω x / v ω 0, (v ω).continuous.div_const _⟩ else 1
  have hum : Measurable u := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro x
    have he : (fun ω => u ω x) = fun ω =>
        if 0 < v ω 0 then v ω x / v ω 0 else 1 := by
      funext ω
      dsimp [u]
      split_ifs <;> rfl
    rw [he]
    exact ((ContinuousMap.measurable_eval x).comp hvm |>.div
      ((ContinuousMap.measurable_eval 0).comp hvm)).ite
      (measurableSet_lt measurable_const ((ContinuousMap.measurable_eval 0).comp hvm))
      measurable_const
  refine ⟨r ∘ f, r ∘ u, hr.comp hfm, hr.comp hum, ?_⟩
  filter_upwards [hV, initialProfile_ae_mem_cicmSlice_provider P S lam,
    brownian_normalized_superposition_ae_mem_cicmSlice_provider P S Z hZ lam s t hst]
    with ω hω hf hu
  obtain ⟨fi, hfi⟩ := hf
  obtain ⟨_, _, ui, hui⟩ := hu
  have hfω : f ω = initialProfile (S.B ω) lam := ContinuousMap.ext hω.1
  have huω : u ω = cicmSliceInclusion ui := by
    apply ContinuousMap.ext
    intro x
    have hp : 0 < v ω 0 := hω.2.1 (⟨t, hst.le⟩, 0)
    change (if 0 < v ω 0 then
      (⟨fun x => v ω x / v ω 0, (v ω).continuous.div_const _⟩ : C(ℝ, ℝ)) else 1) x = _
    rw [ite_eq_left hp]
    change v ω x / v ω 0 = _
    rw [hui.2 x]
    exact congrArg₂ (fun a b : ℝ => a / b) (hω.2.2 t hst x).2 (hω.2.2 t hst 0).2
  change cicmSliceInclusion (r (f ω)) = initialProfile (S.B ω) lam ∧
    IsNormalizedBrownianSuperpositionProfile (Z ω) (S.B ω) lam s t hst
      (cicmSliceInclusion (r (u ω)))
  rw [hfω, ← hfi, hrid, huω, hrid]
  exact ⟨rfl, hui⟩

end KPZInvariance
