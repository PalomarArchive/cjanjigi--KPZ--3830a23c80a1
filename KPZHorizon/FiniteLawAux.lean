module

public import KPZHorizon.StateSpace
public import PathLaws.Queues.Scaling
public import PathLaws.Brownian.DriftedLawsExistence
public import Mathlib.Probability.Independence.Basic

@[expose] public section

/-! # Measure adapters for H's finite Brownian laws

Subtype restriction, independent products and the left-slope event used in H `mubeta`.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open PathLaws.Queues

namespace KPZHorizon

/-- H `mubeta`: a measurable map transports the Brownian characterization. -/
theorem brownian_map_iff {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) (f : Ω → Ω') (hf : Measurable f)
    (B : Ω' → C(ℝ, ℝ)) (hB : Measurable B) (d m : ℝ) :
    PathLaws.is_two_sided_brownian_with_drift B (P.map f) d m ↔
      PathLaws.is_two_sided_brownian_with_drift (B ∘ f) P d m := by
  have hi : IdentDistrib (B ∘ f) B P (P.map f) :=
    ⟨(hB.comp hf).aemeasurable, hB.aemeasurable, (Measure.map_map hB hf).symm⟩
  exact ⟨fun h => PathLaws.brownian_drift_of_identDistrib h hi.symm,
    fun h => PathLaws.brownian_drift_of_identDistrib h hi⟩

/-- H `mubeta`: independence of a finite family can be checked before pushforward. -/
theorem indep_map_iff {Ω Ω' ι : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [Fintype ι] {E : ι → Type*} [∀ i, MeasurableSpace (E i)]
    (P : Measure Ω) [IsProbabilityMeasure P] (f : Ω → Ω') (hf : Measurable f)
    (X : ∀ i, Ω' → E i) (hX : ∀ i, Measurable (X i)) :
    iIndepFun X (P.map f) ↔ iIndepFun (fun i => X i ∘ f) P := by
  rw [iIndepFun_iff_map_fun_eq_pi_map (fun i => (hX i).aemeasurable),
    iIndepFun_iff_map_fun_eq_pi_map (fun i => ((hX i).comp hf).aemeasurable),
    Measure.map_map (Measurable.of_eval hX) hf]
  simp only [Measure.map_map, hX, hf, Function.comp_def]

/-- H `mubeta`: restriction to a measurable full-measure state space preserves the law. -/
theorem supported_subtype_law {E : Type*} [MeasurableSpace E]
    (P : Measure E) [IsProbabilityMeasure P] (S : Set E) (hS : MeasurableSet S)
    (hfull : ∀ᵐ x ∂P, x ∈ S) :
    ∃ Q : Measure S, IsProbabilityMeasure Q ∧ Q.map Subtype.val = P := by
  let Q : Measure S := P.comap Subtype.val
  have hmap : Q.map Subtype.val = P := by
    rw [map_comap_subtype_coe hS, Measure.restrict_eq_self_of_ae_mem hfull]
  have hQ : IsProbabilityMeasure Q := by
    have : IsProbabilityMeasure (Q.map Subtype.val) := hmap.symm ▸ inferInstance
    exact Measure.isProbabilityMeasure_of_map measurable_subtype_coe.aemeasurable
  exact ⟨Q, hQ, hmap⟩

/-- H `mubeta`: each drifted Brownian coordinate has a law on pinned paths. -/
theorem pinned_brownian_law_exists (m : ℝ) :
    ∃ P : Measure PinnedPath, IsProbabilityMeasure P ∧
      PathLaws.is_two_sided_brownian_with_drift Subtype.val P 1 m := by
  obtain ⟨Q, ⟨hQ, hB⟩, _⟩ :=
    PathLaws.existsUnique_two_sided_brownian_with_drift_law_provider 1 m zero_lt_one
  have hz := (PathLaws.is_two_sided_brownian_with_drift_aemeasurable_zero_provider
    Q id 1 m hB).2
  obtain ⟨P, hP, hp⟩ := supported_subtype_law Q {f : C(ℝ, ℝ) | f 0 = 0}
    (isClosed_eq (continuous_eval_const 0) continuous_const).measurableSet hz
  refine ⟨P, hP, ?_⟩
  have h := (brownian_map_iff P Subtype.val measurable_subtype_coe id measurable_id 1 m)
  rw [hp] at h
  exact h.mp hB

/-- H `mubeta`: Brownian paths have their deterministic drift as left slope. -/
theorem brownian_left_slope {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (B : Ω → C(ℝ, ℝ)) (m : ℝ)
    (hB : PathLaws.is_two_sided_brownian_with_drift B P 1 m) :
    ∀ᵐ ω ∂P, has_left_slope (B ω) m := by
  let W : Ω → C(ℝ, ℝ) := fun ω => B ω - PathLaws.linearDriftPath m
  have hW : PathLaws.IsTwoSidedBrownianReal W P := by
    simpa only [Real.sqrt_one, inv_one, one_smul] using hB.2
  have hg := PathLaws.brownian_two_sided_ae_linear_growth_provider
    P (fun _ : Fin 1 => W) (fun _ => hW.1) (fun _ => hW.2.1)
  filter_upwards [hg] with ω hω
  have hlim : Tendsto (fun x : ℝ => W ω x / x) atBot (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨R, hR⟩ := (hω (ε / 2) (half_pos hε)).1
    filter_upwards [eventually_le_atBot (-max (R : ℝ) 1)] with x hx
    have hxneg : x < 0 := lt_of_le_of_lt hx (by simp only [neg_lt_zero]; exact lt_of_lt_of_le zero_lt_one (le_max_right _ _))
    have hr : (R : ℝ) ≤ |x| := by
      rw [abs_of_neg hxneg]
      linarith only [hx, le_max_left (R : ℝ) 1]
    have hb := hR 0 x hr
    rw [Real.dist_eq, sub_zero, abs_div]
    exact (div_le_iff₀ (abs_pos.mpr hxneg.ne)).mpr hb |>.trans_lt (half_lt_self hε)
  have hsum := hlim.add_const m
  change Tendsto (fun x : ℝ => B ω x / x) atBot (𝓝 m)
  rw [zero_add] at hsum
  apply hsum.congr'
  filter_upwards [eventually_lt_atBot (0 : ℝ)] with x hx
  change (B ω x - m * x) / x + m = B ω x / x
  field_simp [hx.ne]
  ring

/-- H, measmap: the scalar path transformation transports the deterministic slope. -/
theorem left_slope_tTransform (γ : PositiveTemperature) (α : ℝ) (f : PinnedPath)
    (a : ℝ) (ha : has_left_slope f a) :
    has_left_slope (tTransformPinned γ α f) (γ.1 * a + α) := by
  have h := ((ha.comp (tendsto_id.const_mul_atBot (sq_pos_of_pos γ.2))).const_mul
    γ.1).add_const α
  apply h.congr'
  filter_upwards [eventually_lt_atBot (0 : ℝ)] with x hx
  change γ.1 * (f (γ.1 ^ 2 * x) / (γ.1 ^ 2 * x)) + α =
    (γ.1⁻¹ * f (γ.1 ^ 2 * x) + α * x) / x
  field_simp [γ.2.ne', hx.ne]

/-- H, proof of itm:shinv: spatial reanchoring preserves every finite left slope. -/
theorem left_slope_reanchor (b : ℝ) (f : PinnedPath) (a : ℝ)
    (ha : has_left_slope f a) : has_left_slope (reanchorPinned b f) a := by
  have ht : Tendsto (fun x : ℝ => x + b) atBot atBot :=
    tendsto_atBot_add_const_right _ b tendsto_id
  have h := ((ha.comp ht).mul
    ((tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_id.const_div_atBot b))).sub
      (tendsto_id.const_div_atBot (f b))
  simp only [add_zero, mul_one, sub_zero] at h
  apply h.congr'
  filter_upwards [eventually_lt_atBot (min 0 (-b))] with x hx
  have hx0 : x ≠ 0 := (lt_of_lt_of_le hx (min_le_left _ _)).ne
  have hxb : x + b ≠ 0 := by
    have hlt := lt_of_lt_of_le hx (min_le_right 0 (-b))
    linarith only [hlt]
  change f (x + b) / (x + b) * (1 + b / x) - f b / x = (f (x + b) - f b) / x
  field_simp [hx0, hxb]

/-- H, measmap: the transformed ordered-slope input remains in its state space. -/
theorem tTransform_mem_ySpace (γ : PositiveTemperature) (α : ℝ) {n : ℕ}
    (Y : Fin n → PinnedPath) (hY : Y ∈ ySpaceReal n) :
    tTransformPaths γ α Y ∈ ySpaceReal n := by
  obtain ⟨a, ha, hm⟩ := hY
  exact ⟨fun i => γ.1 * a i + α,
    fun i => ⟨Set.mem_univ _, left_slope_tTransform γ α (Y i) (a i) (ha i).2⟩,
    fun _ _ hij => add_lt_add_left (mul_lt_mul_of_pos_left (hm hij) γ.2) α⟩

/-- H, proof of itm:shinv: reanchoring preserves the ordered-slope input space. -/
theorem reanchor_mem_ySpace (b : ℝ) {n : ℕ}
    (Y : Fin n → PinnedPath) (hY : Y ∈ ySpaceReal n) :
    reanchorPaths b Y ∈ ySpaceReal n := by
  obtain ⟨a, ha, hm⟩ := hY
  exact ⟨a, fun i => ⟨Set.mem_univ _, left_slope_reanchor b (Y i) (a i) (ha i).2⟩, hm⟩

/-- H, measmap: Brownian scaling and deterministic drift addition give the stated drift. -/
theorem brownian_tTransform {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (B : Ω → C(ℝ, ℝ)) (m : ℝ)
    (hB : PathLaws.is_two_sided_brownian_with_drift B P 1 m)
    (γ : PositiveTemperature) (α : ℝ) :
    PathLaws.is_two_sided_brownian_with_drift
      (fun ω => tTransform γ α (B ω)) P 1 (γ.1 * m + α) := by
  have hb := PathLaws.is_two_sided_brownian_with_drift_rescale_provider
    P B 1 m hB (γ.1 ^ 2) γ.1⁻¹ (pow_ne_zero _ γ.2.ne') (inv_ne_zero γ.2.ne')
  have hd : γ.1⁻¹ ^ 2 * |γ.1 ^ 2| * 1 = 1 := by
    rw [abs_of_pos (sq_pos_of_pos γ.2)]
    field_simp [γ.2.ne']
  have hm : γ.1⁻¹ * γ.1 ^ 2 * m = γ.1 * m := by
    field_simp [γ.2.ne']
  rw [hd, hm] at hb
  refine ⟨zero_lt_one, ?_⟩
  apply hb.2.congr_paths
  apply Filter.Eventually.of_forall
  intro ω
  ext x
  change (Real.sqrt 1)⁻¹ * (γ.1⁻¹ * B ω (γ.1 ^ 2 * x) - γ.1 * m * x) =
    (Real.sqrt 1)⁻¹ * (γ.1⁻¹ * B ω (γ.1 ^ 2 * x) + α * x - (γ.1 * m + α) * x)
  ring

end KPZHorizon
