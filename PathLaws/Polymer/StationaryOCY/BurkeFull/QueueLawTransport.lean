module

public import PathLaws.Queues.Scaling
public import PathLaws.Brownian.MeasureTransport
public import Mathlib.Probability.IdentDistribIndep

@[expose] public section

/-!
# Brownian scaling and transport through the queue graphs

H, `lem:pQscaling` and the product-law clause of `thm:ocy`.
Measurable queue maps and uniqueness transfer a reference construction to
any pair with the same joint input law.
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
open PathLaws.Queues

namespace PathLaws.StationaryOCY.QueueLaw

/-- Subtract the value at zero to obtain a pinned path; H, `QPDpRp`. -/
noncomputable def pinPath (w : C(ℝ, ℝ)) : PinnedPath :=
  ⟨reanchorPath 0 w, by simp [reanchorPath]⟩

/-- Pinning subtracts the reference value; H, `QPDpRp`. -/
theorem pinPath_apply (w : C(ℝ, ℝ)) (t : ℝ) : pinPath w t = w t - w 0 := by
  simp only [pinPath, reanchorPath, ContinuousMap.coe_mk, add_zero]

/-- Pinning is Borel measurable on continuous paths; H, `measmap`. -/
theorem measurable_pinPath : Measurable pinPath :=
  (continuous_reanchorPath_provider 0).measurable.subtype_mk

/-- A path pinned already is unchanged by pinning; H, `QPDpRp`. -/
theorem pinPath_val_of_zero (w : C(ℝ, ℝ)) (hz : w 0 = 0) : (pinPath w).val = w := by
  ext t
  rw [pinPath_apply, hz, sub_zero]

/-- Pinning preserves a drifted Brownian law, since its value at zero is
already zero almost surely; H, `thm:ocy`. -/
theorem brownian_pinPath {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : Ω → C(ℝ, ℝ)} {m : ℝ}
    (hW : is_two_sided_brownian_with_drift W P 1 m) :
    is_two_sided_brownian_with_drift (fun ω => (pinPath (W ω)).val) P 1 m := by
  have hm := is_two_sided_brownian_with_drift_aemeasurable_zero_provider P W 1 m hW
  have he : W =ᵐ[P] fun ω => (pinPath (W ω)).val :=
    hm.2.mono fun ω hω => (pinPath_val_of_zero (W ω) hω).symm
  exact brownian_drift_of_identDistrib hW (IdentDistrib.of_ae_eq hm.1 he)

/-- Two pinned Brownian paths of the same drift have the same path law;
H, `thm:ocy`, product-law reduction. -/
theorem identDistrib_pinned {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {Q : Measure Ω'} (B : Ω → PinnedPath) (B' : Ω' → PinnedPath)
    (m : ℝ)
    (hB : is_two_sided_brownian_with_drift (fun ω => (B ω).val) P 1 m)
    (hB' : is_two_sided_brownian_with_drift (fun ω => (B' ω).val) Q 1 m) :
    IdentDistrib B B' P Q := by
  have hval := identDistrib_two_sided_brownian_with_drift_provider P Q _ _ 1 m hB hB'
  have hincl : MeasurableEmbedding (Subtype.val : PinnedPath → C(ℝ, ℝ)) :=
    MeasurableEmbedding.subtype_coe
      (isClosed_eq (continuous_eval_const 0) continuous_const).measurableSet
  have hm : AEMeasurable B P := hval.aemeasurable_fst.subtype_mk
  have hm' : AEMeasurable B' Q := hval.aemeasurable_snd.subtype_mk
  refine ⟨hm, hm', hincl.map_injective ?_⟩
  rw [AEMeasurable.map_map_of_aemeasurable measurable_subtype_coe.aemeasurable hm,
    AEMeasurable.map_map_of_aemeasurable measurable_subtype_coe.aemeasurable hm']
  exact hval.map_eq

/-- Brownian sublinearity gives the prescribed left slope; H, `Q400`.
This is the domain check before using the measurable queue maps. -/
theorem brownian_left_slope {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (B : Ω → C(ℝ, ℝ)) (m : ℝ)
    (hB : is_two_sided_brownian_with_drift B P 1 m) :
    ∀ᵐ ω ∂P, has_left_slope (B ω) m := by
  let W : Ω → C(ℝ, ℝ) := fun ω => B ω - linearDriftPath m
  have hW : IsTwoSidedBrownianReal W P := by
    simpa only [Real.sqrt_one, inv_one, one_smul] using hB.2
  have hgrowth := brownian_two_sided_ae_linear_growth_provider P
    (fun _ : Fin 1 => W) (fun _ => hW.1) (fun _ => hW.2.1)
  filter_upwards [hgrowth] with ω hω
  -- The arbitrary positive linear bound implies convergence of the ratio.
  have hsublinear : Tendsto (fun x : ℝ => W ω x / x) atBot (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨R, hR⟩ := (hω (ε / 2) (half_pos hε)).1
    filter_upwards [eventually_le_atBot (-max (R : ℝ) 1)] with x hx
    have hx0 : x < 0 := hx.trans_lt (neg_lt_zero.mpr
      (zero_lt_one.trans_le (le_max_right _ _)))
    have hlarge : (R : ℝ) ≤ |x| := by
      rw [abs_of_neg hx0]
      linarith only [hx, le_max_left (R : ℝ) 1]
    rw [Real.dist_eq, sub_zero, abs_div]
    exact ((div_le_iff₀ (abs_pos.mpr hx0.ne)).mpr (hR 0 x hlarge)).trans_lt
      (half_lt_self hε)
  -- Restore the deterministic drift after taking the limit.
  have hsum := hsublinear.add_const m
  rw [zero_add] at hsum
  apply hsum.congr'
  filter_upwards [eventually_lt_atBot (0 : ℝ)] with x hx
  change (B ω x - m * x) / x + m = B ω x / x
  field_simp [hx.ne]
  ring

/-- Brownian space-time scaling preserves diffusivity one and transforms
the drift by `m ↦ γ m + a`; H, `lem:pQscaling`. -/
theorem brownian_tTransform {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (B : Ω → C(ℝ, ℝ)) (m : ℝ)
    (hB : is_two_sided_brownian_with_drift B P 1 m)
    (γ : PositiveTemperature) (a : ℝ) :
    is_two_sided_brownian_with_drift (fun ω => tTransform γ a (B ω))
      P 1 (γ.val * m + a) := by
  have hscale := is_two_sided_brownian_with_drift_rescale_provider P B 1 m hB
    (γ.val ^ 2) γ.val⁻¹ (pow_ne_zero _ γ.property.ne') (inv_ne_zero γ.property.ne')
  have hvariance : γ.val⁻¹ ^ 2 * |γ.val ^ 2| * 1 = 1 := by
    rw [abs_of_pos (sq_pos_of_pos γ.property)]
    field_simp [γ.property.ne']
  have hdrift : γ.val⁻¹ * γ.val ^ 2 * m = γ.val * m := by
    field_simp [γ.property.ne']
  rw [hvariance, hdrift] at hscale
  refine ⟨zero_lt_one, hscale.2.congr_paths (Eventually.of_forall fun ω => ?_)⟩
  ext t
  change (Real.sqrt 1)⁻¹ * (γ.val⁻¹ * B ω (γ.val ^ 2 * t) - γ.val * m * t) =
    (Real.sqrt 1)⁻¹ * (γ.val⁻¹ * B ω (γ.val ^ 2 * t) + a * t -
      (γ.val * m + a) * t)
  ring

/-- Equality of joint input laws transports a reference queue product law
through the measurable graphs; H, `thm:ocy`, product-law clause. -/
theorem transport_product_law {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] (P : Measure Ω) (Q : Measure Ω')
    (β : PositiveTemperature) (B Y : Ω → PinnedPath)
    (B' Y' R' D' : Ω' → PinnedPath)
    (hgraph : ∀ᵐ ω ∂Q, is_r β (B' ω) (Y' ω) (R' ω) ∧
      is_d β (B' ω) (Y' ω) (D' ω))
    (houtput : IdentDistrib (fun ω => (R' ω, D' ω)) (fun ω => (B' ω, Y' ω)) Q Q)
    (hinput : IdentDistrib (fun ω => (B' ω, Y' ω)) (fun ω => (B ω, Y ω)) Q P) :
    ∃ R D : Ω → PinnedPath,
      (∀ᵐ ω ∂P, is_r β (B ω) (Y ω) (R ω) ∧ is_d β (B ω) (Y ω) (D ω)) ∧
      IdentDistrib (fun ω => (R ω, D ω)) (fun ω => (B ω, Y ω)) P P := by
  classical
  obtain ⟨_, dmap, rmap, hmaps, _, hdmap, hrmap⟩ := queue_maps_measurable_provider β
  -- Extend only the path representatives off the measurable queue domain.
  let z : PinnedPath := ⟨0, by simp⟩
  let dm : PinnedPath × PinnedPath → PinnedPath :=
    fun p => if h : queue_domain p.1 p.2 then dmap ⟨p, h⟩ else z
  let rm : PinnedPath × PinnedPath → PinnedPath :=
    fun p => if h : queue_domain p.1 p.2 then rmap ⟨p, h⟩ else z
  have hdm : Measurable dm := hdmap.dite measurable_const measurableSet_queue_domain_provider
  have hrm : Measurable rm := hrmap.dite measurable_const measurableSet_queue_domain_provider
  have hspec (p : PinnedPath × PinnedPath) (hp : queue_domain p.1 p.2) :
      is_r β p.1 p.2 (rm p) ∧ is_d β p.1 p.2 (dm p) := by
    simpa only [rm, dm, dite_eq_left hp] using
      And.intro (hmaps ⟨p, hp⟩).2.2 (hmaps ⟨p, hp⟩).2.1
  have hdomain : ∀ᵐ ω ∂Q, queue_domain (B' ω) (Y' ω) := by
    filter_upwards [hgraph] with ω hω
    obtain ⟨p, hp, _⟩ := hω.1
    simpa only [hp] using p.property.1
  have hdomain' := hinput.ae_mem_snd measurableSet_queue_domain_provider hdomain
  -- Uniqueness identifies the reference outputs with these representatives.
  have heq : (fun ω => (R' ω, D' ω)) =ᵐ[Q]
      fun ω => (rm (B' ω, Y' ω), dm (B' ω, Y' ω)) := by
    filter_upwards [hgraph, hdomain] with ω hω hdom
    have hcanonical := hspec (B' ω, Y' ω) hdom
    have hr := (queue_outputs_exists_unique_provider β (B' ω) (Y' ω) hdom).2.2
    have hrEq : R' ω = rm (B' ω, Y' ω) :=
      hr.unique hω.1 hcanonical.1
    exact Prod.ext hrEq (is_d_unique β _ _ _ _ hω.2 hcanonical.2)
  -- Apply the same measurable map to the identical joint input laws.
  have hcanonical := IdentDistrib.of_ae_eq houtput.aemeasurable_fst heq
  have hmapped := hinput.comp (hrm.prodMk hdm)
  refine ⟨fun ω => rm (B ω, Y ω), fun ω => dm (B ω, Y ω),
    hdomain'.mono (fun ω hω => hspec (B ω, Y ω) hω), ?_⟩
  exact hmapped.symm.trans (hcanonical.symm.trans (houtput.trans hinput))

end PathLaws.StationaryOCY.QueueLaw
