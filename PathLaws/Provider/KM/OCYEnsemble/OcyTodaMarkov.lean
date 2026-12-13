module

public import PathLaws.Polymer.OCY.TodaEntranceCompactMarkov
public import PathLaws.Polymer.OCY.TodaCompactPastCylinders
public import PathLaws.Polymer.OCY.TodaDoobGenerator
public import PathLaws.Frozen.KM.OCYEnsemble.HasTransitionKernels

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ContDiff

namespace PathLaws.Polymer.OCY

/-- The Whittaker witnesses in O'Connell Proposition 8.1 and `gmy`(1)
coincide by uniqueness of the Whittaker value. -/
theorem ocy_whittaker_witness_eq (N : ℕ) (ψ φ : TodaState N → ℝ)
    (hψ : ∀ x, whittaker_value N x (ψ x))
    (hφ : ∀ x, whittaker_value N x (φ x)) : ψ = φ := by
  -- Uniqueness applies at each state, including rank zero.
  funext x
  exact (existsUnique_whittaker_value N x).unique (hψ x) (hφ x)

/-- Restricting an OCY compact path to an earlier window gives the same
path as reading that window directly, as in O'Connell Proposition 8.1. -/
theorem ocy_compact_restriction_eq (N : ℕ) (s t : ℝ≥0) (δ : ℝ)
    (hδ : 0 < δ) (η : EnsemblePaths N) :
    todaCompactRestriction N s t δ (ocyCompactPath N (s + t) δ hδ η) =
      ocyCompactPath N s δ hδ η := by
  -- Both compact paths read the same ensemble at every supported time.
  ext u i
  rfl

/-- The compact endpoint in O'Connell Proposition 8.1 is the current
ensemble state. -/
theorem ocy_compact_endpoint_eq (N : ℕ) (s : PositiveTime) (δ : ℝ)
    (hδ : 0 < δ) (hδs : δ ≤ (s.1 : ℝ)) (η : EnsemblePaths N) :
    todaCompactEval N ⟨s.1, le_of_lt s.2⟩ δ ⟨s.1, hδs, le_rfl⟩
      (ocyCompactPath N ⟨s.1, le_of_lt s.2⟩ δ hδ η) = ensemblePoint N η s := by
  -- Evaluation reads the same ensemble coordinates at the endpoint.
  rfl

/-- The finite past cylinder in O'Connell Proposition 8.1 can be tested on
the restricted compact window for any nonnegative future increment. -/
theorem ocy_pastCylinder_compact_restriction (N : ℕ) (s : PositiveTime)
    (t : ℝ≥0) (A : Set (PastPaths N s)) (hA : A ∈ pastCylinders N s) :
    MeasurableSet A ∧ ∃ (δ : ℝ) (hδ : 0 < δ), δ ≤ (s.1 : ℝ) ∧
      ∃ B : Set C(Icc δ (s.1 : ℝ), Fin (N + 1) → ℝ), MeasurableSet B ∧
        ∀ η : EnsemblePaths N,
          pastRestriction N s η ∈ A ↔
            todaCompactRestriction N ⟨s.1, le_of_lt s.2⟩ t δ
              (ocyCompactPath N (⟨s.1, le_of_lt s.2⟩ + t) δ hδ η) ∈ B := by
  -- Factor the cylinder and retain its cutoff when extending the window.
  obtain ⟨hAmeas, δ, hδ, hδs, B, hB, hfactor⟩ := pastCylinder_compact N s A hA
  refine ⟨hAmeas, δ, hδ, hδs, B, hB, ?_⟩
  intro η
  simpa only [ocy_compact_restriction_eq N ⟨s.1, le_of_lt s.2⟩ t δ hδ η] using
    hfactor η

/-- O'Connell, `gmy`(1), Proposition 8.1 and Section 8: the OCY ensemble
has the Whittaker--Toda transition semigroup and generator. -/
theorem ocy_toda_markov_provider (N : ℕ) (T : OCYTransform N)
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun t w => w t) (W : Measure C(ℝ≥0, ℝ))) :
    ∃ (ψ : TodaState N → ℝ) (K : ℝ≥0 → Kernel (TodaState N) (TodaState N)),
      (∀ x, whittaker_value N x (ψ x)) ∧ ContDiff ℝ ∞ ψ ∧
      is_conservative_transition_semigroup N K ∧
      has_transition_kernels N T W K ∧ has_toda_generator N ψ K := by
  classical
  -- The compact Markov law and generator have the same Whittaker witness.
  obtain ⟨ψ, hψsmooth, hψ, hcompact⟩ := exists_whittaker_ocy_compact_markov N
  obtain ⟨φ, hφsmooth, hφ, hgenerator⟩ :=
    exists_smooth_whittaker_doob_semigroup_generator N
  have hψφ : ψ = φ := ocy_whittaker_witness_eq N ψ φ hψ hφ
  subst φ
  obtain ⟨_, K, hKsem, hKdensity, hmarkov⟩ := hcompact W hW
  obtain ⟨_, J, hJsem, hJgen, hJdensity⟩ := hgenerator W hW
  -- The literal normalized densities and endpoint maps determine one kernel.
  have hKJ : K = J := by
    funext t
    apply Kernel.ext
    intro x
    rw [hKdensity t x, hJdensity t x]
  subst J
  refine ⟨ψ, K, hψ, hψsmooth, hKsem, ?_, hJgen⟩
  -- Extend the compact-window identities from cylinders to the entire past.
  intro s t
  let : IsMarkovKernel (K t) := hKsem.1 t
  apply past_future_condDistrib_of_cylinders (brownianInputLaw N W) N s t T.1
    (measurable_ocy_transform_provider N T) (K t)
  intro A hA B hB
  -- Choose a single positive window containing every cylinder observation.
  obtain ⟨hAm, δ, hδ, hδs, S, hSm, hfactor⟩ :=
    ocy_pastCylinder_compact_restriction N s t A hA
  let q : ℝ≥0 := ⟨s.1, le_of_lt s.2⟩
  change Set C(Icc δ (q : ℝ), Fin (N + 1) → ℝ) at S
  have hSmq : MeasurableSet S := hSm
  let μ := brownianInputLaw N W
  let F := fun w => ocyCompactPath N (q + t) δ hδ (T.1 w)
  let U := todaCompactRestriction N q t δ
  let us : Icc δ (q : ℝ) := ⟨s.1, hδs, le_rfl⟩
  let ut : Icc δ ((q + t : ℝ≥0) : ℝ) :=
    ⟨q + t, hδs.trans (by exact_mod_cast (le_self_add : q ≤ q + t)), le_rfl⟩
  let V := todaCompactEval N q δ us
  let Z := todaCompactEval N (q + t) δ ut
  let X := fun w => pastRestriction N s (T.1 w)
  let Y := fun w => ensemblePoint N (T.1 w)
    ⟨s.1 + t, add_pos_of_pos_of_nonneg s.2 t.2⟩
  have hF : Measurable F := (measurable_ocyCompactPath N (q + t) δ hδ).comp
    (measurable_ocy_transform_provider N T)
  have hU : Measurable U := (continuous_todaCompactRestriction N q t δ).measurable
  have hV : Measurable V := (continuous_todaCompactEval N q δ us).measurable
  have hZ : Measurable Z := (continuous_todaCompactEval N (q + t) δ ut).measurable
  have hX : Measurable X := (measurable_pastRestriction N s).comp
    (measurable_ocy_transform_provider N T)
  have hsets : X ⁻¹' A = (U ∘ F) ⁻¹' S := by
    ext w
    exact hfactor (T.1 w)
  have hcurrent (w : InputPaths N) : V (U (F w)) = ensemblePoint N (T.1 w) s := by
    change todaCompactEval N q δ us
      (todaCompactRestriction N q t δ (ocyCompactPath N (q + t) δ hδ (T.1 w))) = _
    rw [ocy_compact_restriction_eq N q t δ hδ (T.1 w)]
    exact ocy_compact_endpoint_eq N s δ hδ hδs (T.1 w)
  have hfuture (w : InputPaths N) : Z (F w) = Y w := by
    rfl
  -- Evaluate the compact joint law on the cylinder rectangle.
  have hjoint := hmarkov T q t δ hδ hδs
  change (Measure.map (fun p => (U p, Z p)) (Measure.map F μ)) =
    (Measure.map U (Measure.map F μ)) ⊗ₘ ((K t).comap V hV) at hjoint
  have hrect := congrArg (fun m => m (S ×ˢ B)) hjoint
  rw [Measure.map_map (hU.prodMk hZ) hF,
    Measure.map_apply ((hU.prodMk hZ).comp hF) (hSmq.prod hB),
    Measure.compProd_apply_prod hSmq hB] at hrect
  have hleft : (fun w => (X w, Y w)) ⁻¹' (A ×ˢ B) =
      (fun w => (U (F w), Z (F w))) ⁻¹' (S ×ˢ B) := by
    ext w
    simp only [mem_preimage, mem_prod]
    exact and_congr (hfactor (T.1 w)) (by rw [hfuture w])
  change μ ((fun w => (U (F w), Z (F w))) ⁻¹' (S ×ˢ B)) = _ at hrect
  rw [← hleft] at hrect
  -- Pull both restricted kernel integrals back to the original input law.
  rw [Measure.map_map hU hF] at hrect
  simp only [Kernel.comap_apply] at hrect
  change μ ((fun w => (X w, Y w)) ⁻¹' (A ×ˢ B)) =
    ∫⁻ a in S, ((fun x => K t x B) ∘ V) a ∂(Measure.map (U ∘ F) μ) at hrect
  rw [setLIntegral_map hSmq ((Kernel.measurable_coe (K t) hB).comp hV)
    (hU.comp hF)] at hrect
  change μ ((fun w => (X w, Y w)) ⁻¹' (A ×ˢ B)) =
    ∫⁻ p in A, ((fun x => K t x B) ∘ (fun p : PastPaths N s =>
      fun i => p i ⟨s, le_rfl⟩)) p ∂(Measure.map X μ)
  rw [setLIntegral_map hAm
    ((Kernel.measurable_coe (K t) hB).comp (measurable_past_state_eval N s ⟨s, le_rfl⟩)) hX]
  rw [hsets]
  convert hrect using 1
  apply lintegral_congr
  intro w
  change K t (fun i => pastRestriction N s (T.1 w) i ⟨s, le_rfl⟩) B =
    K t (V (U (F w))) B
  rw [pastRestriction_endpoint, hcurrent]

end PathLaws.Polymer.OCY

end
