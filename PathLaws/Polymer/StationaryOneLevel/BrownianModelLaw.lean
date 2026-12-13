module

public import PathLaws.Polymer.StationaryOneLevel.ModelDomain
public import PathLaws.Polymer.StationaryOCY.BurkeAux
public import PathLaws.Brownian.MeasureTransport

@[expose] public section

/-!
# Brownian inputs on the one-level model domain

R `B_poly` supplies the common polynomial-growth event. The deterministic
domain theorem then gives the original and mollified integrals in Z `eq:Z`
and `eq:mollification`, as in pinned ZH-E6 §7.3.
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal

namespace PathLaws.StationaryOneLevel

/-- Independent Brownian inputs have a unique realization on the actual
one-level model domain, preserving their joint law; Z `eq:Z`, R `B_poly`,
and pinned ZH-E6 §7.3. -/
theorem brownian_model_law
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (β : PositiveReal) (φ : ℝ → ℝ) (hφ : is_mollifier φ)
    (B : Fin 2 → Ω → C(ℝ, ℝ))
    (hB : ∀ i, IsTwoSidedBrownianReal (B i) P)
    (hind : IndepFun (B 0) (B 1) P) :
    ∃! μ : Measure (Model β φ),
      IsProbabilityMeasure μ ∧
      μ.map Subtype.val = P.map (fun ω i t => B i ω t) ∧
      (∀ i, IsTwoSidedBrownianReal (fun M => originalPath M i) μ) ∧
      IndepFun (fun M => originalPath M 0)
        (fun M => originalPath M 1) μ := by
  -- R's common envelope supplies every integral domain before restriction.
  have hdomain : ∀ᵐ ω ∂P, model_domain β φ (fun i t => B i ω t) := by
    let θ : BrownianGrowthExponent := ⟨3 / 4, by norm_num, by norm_num⟩
    have hfinite := (polynomial_brownian_envelope_moments_provider θ P B hB).1
    filter_upwards [hfinite] with ω hω
    obtain ⟨hm, hb⟩ := polynomialBrownianEnvelope_bound_provider θ (fun i => B i ω) hω
    exact model_domain_of_polynomial_provider β φ hφ (fun i t => B i ω t)
      (fun i => (B i ω).continuous) _ hm hb
  -- Restrict to one common event, retaining the original sample law.
  obtain ⟨S, hSae, _, hSdomain⟩ := hdomain.exists_measurable_mem
  obtain ⟨ν, hν, _⟩ := StationaryOCY.existsUnique_subtype_law P S hSae
  have : IsProbabilityMeasure ν := hν.1
  have hνlaw : HasLaw (Subtype.val : S → Ω) P ν :=
    ⟨measurable_subtype_coe.aemeasurable, hν.2⟩
  -- Evaluation is measurable, so the actual environment lifts to the model subtype.
  have hpaths : AEMeasurable (fun ω i => B i ω) P :=
    AEMeasurable.of_eval fun i => (hB i).aemeasurable_and_zero_provider.1
  have heval : Measurable (fun w : Fin 2 → C(ℝ, ℝ) => fun i t => w i t) :=
    Measurable.of_eval fun i => Measurable.of_eval fun t =>
      (ContinuousMap.measurable_eval t).comp (measurable_pi_apply i)
  have henv : AEMeasurable (fun ω i t => B i ω t) P :=
    heval.comp_aemeasurable hpaths
  let L : S → Model β φ := fun ω =>
    ⟨fun i t => B i ω.val t, hSdomain ω.val ω.property⟩
  have henvν : AEMeasurable (fun ω : S => fun i t => B i ω.val t) ν :=
    (hν.2.symm ▸ henv).comp_aemeasurable hνlaw.aemeasurable
  have hL : AEMeasurable L ν :=
    henvν.subtype_mk (hfs := fun ω => hSdomain ω.val ω.property)
  let μ := ν.map L
  have hLlaw : HasLaw L μ ν := ⟨hL, rfl⟩
  have : IsProbabilityMeasure μ := hLlaw.isProbabilityMeasure_iff.mp inferInstance
  have hμmap : μ.map Subtype.val = P.map (fun ω i t => B i ω t) := by
    rw [show μ = ν.map L from rfl,
      AEMeasurable.map_map_of_aemeasurable measurable_subtype_coe.aemeasurable hL]
    exact (HasLaw.mk henv rfl |>.comp hνlaw).map_eq
  -- Preserve the joint continuous-path law, then transport Brownian laws and independence.
  let J (ω : Ω) := (B 0 ω, B 1 ω)
  have hJ : AEMeasurable J P :=
    (hB 0).aemeasurable_and_zero_provider.1.prodMk
      (hB 1).aemeasurable_and_zero_provider.1
  have hJlaw : HasLaw J (P.map J) P := ⟨hJ, rfl⟩
  have hmodel : HasLaw (fun M : Model β φ => (originalPath M 0, originalPath M 1))
      (P.map J) μ :=
    HasLaw.comp_of_hasLaw_comp
      ((measurable_originalPath 0).prodMk (measurable_originalPath 1)).aemeasurable
      hLlaw HasLaw.id (hJlaw.comp hνlaw)
  have hdist := hJlaw.identDistrib hmodel
  have hμB (i : Fin 2) : IsTwoSidedBrownianReal (fun M => originalPath M i) μ := by
    fin_cases i
    · exact (hB 0).of_identDistrib (hdist.comp measurable_fst)
    · exact (hB 1).of_identDistrib (hdist.comp measurable_snd)
  refine ⟨μ, ⟨inferInstance, hμmap, hμB, indepFun_of_identDistrib_pair hind hdist⟩, ?_⟩
  -- The inclusion determines measures on the induced subtype sigma-field.
  intro μ' hμ'
  ext T hT
  obtain ⟨U, hU, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hT
  rw [← Measure.map_apply measurable_subtype_coe hU,
    ← Measure.map_apply measurable_subtype_coe hU, hμ'.2.1, hμmap]

end PathLaws.StationaryOneLevel
