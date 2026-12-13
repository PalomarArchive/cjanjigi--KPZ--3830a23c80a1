module

public import KPZHorizon.FiniteLawAux
public import PathLaws.Queues.Scaling
public import PathLaws.Brownian.DriftedLawsExistence
public import Mathlib.Probability.Independence.Basic
public import KPZHorizon.Frozen.FiniteLaw.OrderedDrifts
public import KPZHorizon.Frozen.FiniteLaw.IsNu
public import KPZHorizon.Frozen.FiniteLaw.IsMu
public import KPZHorizon.Frozen.FiniteLaw.TTransformDrifts
public import KPZHorizon.Frozen.FiniteLaw.UnitTemperatureDrifts

@[expose] public section

/-! # Finite Brownian input and queue-output laws

Providers for H `mubeta`, `lem:pQscaling` and the proof of `itm:shinv`.
The pushforward uses the ordered-slope subtype, as required by KH-E16.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open PathLaws.Queues

namespace KPZHorizon

/-- H, mubeta: independence and the coordinate Brownian laws determine the input law. -/
theorem nu_unique {n : ℕ} (lam : OrderedDrifts n)
    (ν ν' : Measure (Fin n → PinnedPath)) (hν : is_nu lam ν) (hν' : is_nu lam ν') :
    ν = ν' := by
  let V : (Fin n → PinnedPath) → Fin n → C(ℝ, ℝ) := fun Y i => (Y i).1
  have hV : Measurable V := Measurable.of_eval fun i =>
    measurable_subtype_coe.comp (measurable_pi_apply i)
  have he : MeasurableEmbedding V := hV.measurableEmbedding (by
    intro Y Z h
    funext i
    exact Subtype.ext (congrFun h i))
  -- The joint path law is the product of its uniquely determined marginals.
  apply he.map_injective
  have hp := hν.2.1.map_fun_eq_pi_map (fun i =>
    (measurable_subtype_coe.comp (measurable_pi_apply i)).aemeasurable)
  have hp' := hν'.2.1.map_fun_eq_pi_map (fun i =>
    (measurable_subtype_coe.comp (measurable_pi_apply i)).aemeasurable)
  exact hp.trans ((congrArg Measure.pi (funext fun i =>
    (PathLaws.identDistrib_two_sided_brownian_with_drift_provider
      ν ν' _ _ 1 (lam.1 i) (hν.2.2 i) (hν'.2.2 i)).map_eq)).trans hp'.symm)

/-- H, preceding `mubeta`: each deterministic ordered drift vector has exactly
one product Brownian input law on the finite pinned-path product. -/
theorem nu_exists_unique_provider (n : ℕ) (lam : OrderedDrifts n) :
    ∃! ν : Measure (Fin n → PinnedPath), is_nu lam ν := by
  classical
  -- Construct H's independent product of the pinned Brownian coordinate laws.
  choose P hP hB using fun i : Fin n => pinned_brownian_law_exists (lam.1 i)
  let (i : Fin n) : IsProbabilityMeasure (P i) := hP i
  let ν := Measure.pi P
  have hν : is_nu lam ν := by
    refine ⟨inferInstance, iIndepFun_pi (fun _ => measurable_subtype_coe.aemeasurable), ?_⟩
    intro i
    have h := brownian_map_iff ν (fun Y => Y i) (measurable_pi_apply i)
      Subtype.val measurable_subtype_coe 1 (lam.1 i)
    rw [(measurePreserving_eval P i).map_eq] at h
    exact h.mp (hB i)
  exact ⟨ν, hν, fun ν' hν' => nu_unique lam ν' ν hν' hν⟩

/-- H, preceding `mubeta`: the product input has the specified left slopes on
one full event and is supported on the ordered-slope state space. -/
-- ERRATUM KH-E16: make the measurable full-measure support explicit.
theorem nu_supported_provider {n : ℕ} (lam : OrderedDrifts n)
    (ν : Measure (Fin n → PinnedPath)) (hν : is_nu lam ν) :
    (∀ᵐ Y ∂ν, ∀ i : Fin n, has_left_slope (Y i) (lam.1 i)) ∧
      ν (ySpaceReal n) = 1 := by
  let : IsProbabilityMeasure ν := hν.1
  -- Intersect the finitely many Brownian slope events, retaining the given drift vector.
  have hs : ∀ᵐ Y ∂ν, ∀ i : Fin n, has_left_slope (Y i) (lam.1 i) :=
    ae_all_iff.mpr fun i => brownian_left_slope ν _ (lam.1 i) (hν.2.2 i)
  refine ⟨hs, (mem_ae_iff_prob_eq_one
    (measurableSet_ySpace_provider n Set.univ MeasurableSet.univ)).mp ?_⟩
  filter_upwards [hs] with Y hY
  exact ⟨lam.1, fun i => ⟨Set.mem_univ _, hY i⟩, lam.2⟩

/-- H, mubeta: unique inputs and the unique queue graph determine the output law. -/
theorem mu_unique (β : PositiveTemperature) {n : ℕ} (lam : OrderedDrifts n)
    (μ μ' : Measure (Fin n → PinnedPath)) (hμ : is_mu β lam μ) (hμ' : is_mu β lam μ') :
    μ = μ' := by
  obtain ⟨ν, hν, F, hF, mF, rfl⟩ := hμ
  obtain ⟨ν', hν', G, hG, mG, rfl⟩ := hμ'
  have he := (MeasurableEmbedding.subtype_coe
    (measurableSet_ySpace_provider n Set.univ MeasurableSet.univ)).map_injective
    (nu_unique lam _ _ hν hν')
  subst ν'
  have hFG : F = G := by
    funext Y
    apply Subtype.ext
    exact (script_d_exists_unique_provider β n Set.univ Y.1 Y.2).unique (hF Y) (hG Y)
  rw [hFG]

/-- H `lem:mubetaweak` and `itm:KPZHBM`: the one-coordinate queue output
has exactly its Brownian input law. -/
theorem mu_singleton_brownian (β : PositiveTemperature) (lam : OrderedDrifts 1)
    (μ : Measure (Fin 1 → PinnedPath)) (hμ : is_mu β lam μ) :
    PathLaws.is_two_sided_brownian_with_drift
      (fun Y : Fin 1 → PinnedPath => (Y 0).1) μ 1 (lam.1 0) := by
  obtain ⟨ν, hν, F, hF, mF, rfl⟩ := hμ
  -- The first right-nested queue is the identity, with no queue operation.
  have hi (Y : ySpaceReal 1) : (F Y).1 0 = Y.1 0 := hF Y 0
  have hb := (brownian_map_iff ν Subtype.val measurable_subtype_coe
    (fun Y : Fin 1 → PinnedPath => (Y 0).1)
    (measurable_subtype_coe.comp (measurable_pi_apply 0)) 1 (lam.1 0)).mp
      (hν.2.2 0)
  apply (brownian_map_iff ν (fun Y => (F Y).1)
    (measurable_subtype_coe.comp mF) (fun Y : Fin 1 → PinnedPath => (Y 0).1)
    (measurable_subtype_coe.comp (measurable_pi_apply 0)) 1 (lam.1 0)).mpr
  simpa only [Function.comp_def, hi] using hb

/-- H, `mubeta`: every positive temperature and deterministic ordered drift
vector have exactly one queue-output law. This does not select a measure. -/
theorem mu_exists_unique_provider (β : PositiveTemperature) (n : ℕ) (lam : OrderedDrifts n) :
    ∃! μ : Measure (Fin n → PinnedPath), is_mu β lam μ := by
  obtain ⟨ν, hν, _⟩ := nu_exists_unique_provider n lam
  let : IsProbabilityMeasure ν := hν.1
  -- Realize the full-measure ordered-slope input on its actual subtype.
  obtain ⟨νY, hνY, hmap⟩ := supported_subtype_law ν (ySpaceReal n)
    (measurableSet_ySpace_provider n Set.univ MeasurableSet.univ)
    ((mem_ae_iff_prob_eq_one
      (measurableSet_ySpace_provider n Set.univ MeasurableSet.univ)).mpr
        (nu_supported_provider lam ν hν).2)
  obtain ⟨F, hF, mF⟩ := script_d_map_measurable_provider β n Set.univ MeasurableSet.univ
  let μ := νY.map (fun Y => (F Y).1)
  have hμ : is_mu β lam μ := ⟨νY, hmap.symm ▸ hν, F, hF, mF, rfl⟩
  exact ⟨μ, hμ, fun μ' hμ' => mu_unique β lam μ' μ hμ' hμ⟩

/-- H, `mubeta`: realize the input on its full-measure state space, take a
measurable queue map there, and obtain precisely the output law by pushforward. -/
-- ERRATUM KH-E16: restrict to the ordered-slope support instead of totalizing the queue.
theorem mu_pushforward_on_ySpace_provider (β : PositiveTemperature) {n : ℕ}
    (lam : OrderedDrifts n) (ν : Measure (Fin n → PinnedPath)) (hν : is_nu lam ν) :
    ∃ νY : Measure (ySpaceReal n), IsProbabilityMeasure νY ∧
      Measure.map Subtype.val νY = ν ∧
      ∃ F : ySpaceReal n → xSpaceReal n,
        (∀ Y, is_script_d β Y.1 (F Y).1) ∧ Measurable F ∧
          ∀ μ : Measure (Fin n → PinnedPath),
            is_mu β lam μ ↔ μ = Measure.map (fun Y => (F Y).1) νY := by
  let : IsProbabilityMeasure ν := hν.1
  -- Restrict the Brownian input and use H's measurable queue realization.
  obtain ⟨νY, hνY, hmap⟩ := supported_subtype_law ν (ySpaceReal n)
    (measurableSet_ySpace_provider n Set.univ MeasurableSet.univ)
    ((mem_ae_iff_prob_eq_one
      (measurableSet_ySpace_provider n Set.univ MeasurableSet.univ)).mpr
        (nu_supported_provider lam ν hν).2)
  obtain ⟨F, hF, mF⟩ := script_d_map_measurable_provider β n Set.univ MeasurableSet.univ
  refine ⟨νY, hνY, hmap, F, hF, mF, fun μ => ?_⟩
  have hμ : is_mu β lam (νY.map (fun Y => (F Y).1)) :=
    ⟨νY, hmap.symm ▸ hν, F, hF, mF, rfl⟩
  exact ⟨fun h => mu_unique β lam μ _ h hμ, fun h => h.symm ▸ hμ⟩

/-- H, `mubeta`: the pushforward is a probability law supported on `X_n^ℝ`. -/
-- ERRATUM KH-E16: record the output law's measurable support.
theorem mu_probability_supported_provider (β : PositiveTemperature) {n : ℕ}
    (lam : OrderedDrifts n) (μ : Measure (Fin n → PinnedPath)) (hμ : is_mu β lam μ) :
    IsProbabilityMeasure μ ∧ μ (xSpaceReal n) = 1 := by
  obtain ⟨ν, hν, F, hF, mF, rfl⟩ := hμ
  let : IsProbabilityMeasure (ν.map Subtype.val) := hν.1
  let : IsProbabilityMeasure ν :=
    Measure.isProbabilityMeasure_of_map measurable_subtype_coe.aemeasurable
  have m : Measurable (fun Y => (F Y).1) := measurable_subtype_coe.comp mF
  refine ⟨(Measure.isProbabilityMeasure_map_iff m.aemeasurable).mpr inferInstance, ?_⟩
  -- Every queue output lies in the image state space, on the same full event.
  have mx : MeasurableSet (xSpaceReal n) :=
    measurableSet_xSpace_provider n Set.univ MeasurableSet.univ
  rw [Measure.map_apply m mx]
  have he : (fun Y => (F Y).1) ⁻¹' xSpaceReal n = Set.univ := by
    ext Y
    simp only [Set.mem_preimage, Set.mem_univ, iff_true]
    exact (F Y).2
  rw [he, measure_univ]

/-- H, `diff` coordinatewise for `definition of script hat D`:
scaling commutes with the full finite queue vector. -/
theorem is_script_d_tTransform_provider (β γ : PositiveTemperature) (α : ℝ) {n : ℕ}
    (Y η : Fin n → PinnedPath) (hη : is_script_d β Y η) :
    is_script_d (temperatureProduct β γ) (tTransformPaths γ α Y)
      (tTransformPaths γ α η) := by
  -- Apply H's iterate scaling identity to each input prefix.
  intro i
  exact is_d_iterate_tTransform_provider β γ α i.1 (pathPrefix Y i) (η i) (hη i)

/-- H, `diff` at `γ=1`: common drift addition commutes with the finite queue vector. -/
theorem is_script_d_addDrift_provider (β : PositiveTemperature) (α : ℝ) {n : ℕ}
    (Y η : Fin n → PinnedPath) (hη : is_script_d β Y η) :
    is_script_d β (fun i => addDriftPinned α (Y i))
      (fun i => addDriftPinned α (η i)) := by
  -- Specialize H's iterate drift identity to each input prefix.
  intro i
  exact is_d_iterate_addDrift_provider β α i.1 (pathPrefix Y i) (η i) (hη i)

/-- H, proof of `itm:shinv`: reanchoring each input reanchors its entire queue vector. -/
theorem is_script_d_reanchor_provider (β : PositiveTemperature) (a : ℝ) {n : ℕ}
    (Y η : Fin n → PinnedPath) (hη : is_script_d β Y η) :
    is_script_d β (reanchorPaths a Y) (reanchorPaths a η) := by
  -- Apply the spatial reanchoring identity to each input prefix.
  intro i
  exact is_d_iterate_reanchor_provider β a i.1 (pathPrefix Y i) (η i) (hη i)

/-- H, measmap: transform each independent Brownian coordinate. -/
theorem is_nu_tTransform (γ : PositiveTemperature) (α : ℝ) {n : ℕ}
    (lam : OrderedDrifts n) (ν : Measure (Fin n → PinnedPath)) (hν : is_nu lam ν) :
    is_nu (tTransformDrifts γ α lam) (ν.map (tTransformPaths γ α)) := by
  let : IsProbabilityMeasure ν := hν.1
  have mt := tTransform_measurable_provider γ α n
  have mc (i : Fin n) : Measurable (fun Y : Fin n → PinnedPath => (Y i).1) :=
    measurable_subtype_coe.comp (measurable_pi_apply i)
  refine ⟨(Measure.isProbabilityMeasure_map_iff mt.2.2.aemeasurable).mpr inferInstance,
    (indep_map_iff ν _ mt.2.2 _ mc).mpr ?_, fun i => ?_⟩
  · exact hν.2.1.comp (fun _ => tTransform γ α) (fun _ => mt.1)
  · apply (brownian_map_iff ν _ mt.2.2 _ (mc i) 1 _).mpr
    exact brownian_tTransform ν _ (lam.1 i) (hν.2.2 i) γ α

/-- H, proof of itm:shinv: reanchor each independent Brownian coordinate. -/
theorem is_nu_reanchor (a : ℝ) {n : ℕ} (lam : OrderedDrifts n)
    (ν : Measure (Fin n → PinnedPath)) (hν : is_nu lam ν) :
    is_nu lam (ν.map (reanchorPaths a)) := by
  let : IsProbabilityMeasure ν := hν.1
  have mr := reanchor_measurable_provider a n
  have mc (i : Fin n) : Measurable (fun Y : Fin n → PinnedPath => (Y i).1) :=
    measurable_subtype_coe.comp (measurable_pi_apply i)
  refine ⟨(Measure.isProbabilityMeasure_map_iff mr.2.aemeasurable).mpr inferInstance,
    (indep_map_iff ν _ mr.2 _ mc).mpr ?_, fun i => ?_⟩
  · exact hν.2.1.comp (fun _ => PathLaws.reanchorPath a)
      (fun _ => (PathLaws.continuous_reanchorPath_provider a).measurable)
  · apply (brownian_map_iff ν _ mr.2 _ (mc i) 1 _).mpr
    exact PathLaws.is_two_sided_brownian_with_drift_reanchor_provider
      ν _ 1 (lam.1 i) (hν.2.2 i) a

/-- H, measmap and itm:shinv: commuting measurable maps transport the queue law. -/
theorem mu_map_of_commutes (β β' : PositiveTemperature) {n : ℕ}
    (lam lam' : OrderedDrifts n) (Φ : (Fin n → PinnedPath) → Fin n → PinnedPath)
    (mΦ : Measurable Φ) (hΦ : ∀ Y ∈ ySpaceReal n, Φ Y ∈ ySpaceReal n)
    (hD : ∀ Y η, is_script_d β Y η → is_script_d β' (Φ Y) (Φ η))
    (hνΦ : ∀ ν, is_nu lam ν → is_nu lam' (ν.map Φ))
    (μ : Measure (Fin n → PinnedPath)) (hμ : is_mu β lam μ) :
    is_mu β' lam' (μ.map Φ) := by
  obtain ⟨ν, hν, F, hF, mF, rfl⟩ := hμ
  -- Transform the input within the actual ordered-slope subtype.
  let T : ySpaceReal n → ySpaceReal n := fun Y => ⟨Φ Y.1, hΦ Y.1 Y.2⟩
  have mT : Measurable T := (mΦ.comp measurable_subtype_coe).subtype_mk
  have hv : (ν.map T).map Subtype.val = (ν.map Subtype.val).map Φ := by
    rw [Measure.map_map measurable_subtype_coe mT,
      Measure.map_map mΦ measurable_subtype_coe]
    rfl
  obtain ⟨G, hG, mG⟩ := script_d_map_measurable_provider β' n Set.univ MeasurableSet.univ
  refine ⟨ν.map T, hv.symm ▸ hνΦ _ hν, G, hG, mG, ?_⟩
  -- Both compositions solve the same queue graph, so uniqueness makes the square commute.
  have he (Y : ySpaceReal n) : Φ (F Y).1 = (G (T Y)).1 := by
    exact (script_d_exists_unique_provider β' n Set.univ (T Y).1 (T Y).2).unique
      (hD Y.1 (F Y).1 (hF Y)) (hG (T Y))
  calc
    _ = ν.map (fun Y => Φ (F Y).1) :=
      Measure.map_map mΦ (measurable_subtype_coe.comp mF)
    _ = ν.map (fun Y => (G (T Y)).1) := congrArg (fun f => ν.map f) (funext he)
    _ = _ := (Measure.map_map
      (show Measurable (fun Y : ySpaceReal n => (G Y).1) from
        measurable_subtype_coe.comp mG) mT).symm

/-- H, proof of `measmap`: the product Brownian inputs scale to the transformed drifts. -/
theorem nu_tTransform_provider (γ : PositiveTemperature) (α : ℝ) {n : ℕ} (lam : OrderedDrifts n)
    (ν ν' : Measure (Fin n → PinnedPath)) (hν : is_nu lam ν)
    (hν' : is_nu (tTransformDrifts γ α lam) ν') :
    Measure.map (tTransformPaths γ α) ν = ν' := by
  -- H's transformed independent Brownian inputs have the unique transformed law.
  exact nu_unique _ _ _ (is_nu_tTransform γ α lam ν hν) hν'

/-- H, `measmap`: `μ_β^{λ̄} ∘ (T^n_{γ,α})⁻¹ = μ_{βγ}^{γλ̄+α}`. -/
theorem mu_tTransform_provider (β γ : PositiveTemperature) (α : ℝ) {n : ℕ} (lam : OrderedDrifts n)
    (μ μ' : Measure (Fin n → PinnedPath)) (hμ : is_mu β lam μ)
    (hμ' : is_mu (temperatureProduct β γ) (tTransformDrifts γ α lam) μ') :
    Measure.map (tTransformPaths γ α) μ = μ' := by
  -- H's deterministic scaling identity makes the measurable queue diagram commute.
  have h := mu_map_of_commutes β (temperatureProduct β γ) lam
    (tTransformDrifts γ α lam) (tTransformPaths γ α)
    (tTransform_measurable_provider γ α n).2.2
    (tTransform_mem_ySpace γ α) (fun Y η hη => is_script_d_tTransform_provider β γ α Y η hη)
    (fun ν hν => is_nu_tTransform γ α lam ν hν) μ hμ
  exact mu_unique _ _ _ _ h hμ'

/-- H, `temp1`: `μ_β^{λ̄} = μ_1^{β⁻¹λ̄} ∘ (T^n_β)⁻¹`. -/
theorem mu_unit_temperature_provider (β : PositiveTemperature) {n : ℕ} (lam : OrderedDrifts n)
    (μ μ₁ : Measure (Fin n → PinnedPath)) (hμ : is_mu β lam μ)
    (hμ₁ : is_mu unitTemperature (unitTemperatureDrifts β lam) μ₁) :
    μ = Measure.map (tTransformPaths β 0) μ₁ := by
  -- Specialize H's scaling law to unit input temperature and the divided drifts.
  have ht : temperatureProduct unitTemperature β = β := by
    apply Subtype.ext
    exact one_mul β.1
  have hl : tTransformDrifts β 0 (unitTemperatureDrifts β lam) = lam := by
    apply Subtype.ext
    funext i
    change β.1 * (lam.1 i / β.1) + 0 = lam.1 i
    field_simp [β.2.ne']
    ring
  exact (mu_tTransform_provider unitTemperature β 0 (unitTemperatureDrifts β lam)
    μ₁ μ hμ₁ (by simpa only [ht, hl] using hμ)).symm

/-- H, `measmap` at `γ=1`: common drift addition shifts all finite-law parameters. -/
theorem mu_addDrift_provider (β : PositiveTemperature) (α : ℝ) {n : ℕ} (lam : OrderedDrifts n)
    (μ μ' : Measure (Fin n → PinnedPath)) (hμ : is_mu β lam μ)
    (hμ' : is_mu β (tTransformDrifts unitTemperature α lam) μ') :
    Measure.map (fun Y i => addDriftPinned α (Y i)) μ = μ' := by
  -- Set the spatial scale to one in H's scaling law.
  have h := mu_tTransform_provider β unitTemperature α lam μ μ' hμ
    (by simpa only [temperatureProduct_unit] using hμ')
  have he : tTransformPaths unitTemperature α (n := n) =
      (fun Y i => addDriftPinned α (Y i)) := by
    funext Y i
    exact tTransformPinned_unit α (Y i)
  rwa [he] at h

/-- H, proof of `itm:shinv`: independent Brownian inputs have stationary spatial increments. -/
theorem nu_reanchor_provider (a : ℝ) {n : ℕ} (lam : OrderedDrifts n)
    (ν : Measure (Fin n → PinnedPath)) (hν : is_nu lam ν) :
    Measure.map (reanchorPaths a) ν = ν := by
  -- Stationary Brownian increments retain independence and all coordinate laws.
  exact nu_unique lam _ ν (is_nu_reanchor a lam ν hν) hν

/-- H, proof of `itm:shinv`: the finite output law is invariant under spatial reanchoring. -/
theorem mu_reanchor_provider (β : PositiveTemperature) (a : ℝ) {n : ℕ} (lam : OrderedDrifts n)
    (μ : Measure (Fin n → PinnedPath)) (hμ : is_mu β lam μ) :
    Measure.map (reanchorPaths a) μ = μ := by
  -- The reanchoring diagram commutes, and its input law is unchanged.
  have h := mu_map_of_commutes β β lam lam (reanchorPaths a)
    (reanchor_measurable_provider a n).2 (reanchor_mem_ySpace a)
    (fun Y η hη => is_script_d_reanchor_provider β a Y η hη)
    (fun ν hν => is_nu_reanchor a lam ν hν) μ hμ
  exact mu_unique β lam _ μ h hμ

end KPZHorizon
