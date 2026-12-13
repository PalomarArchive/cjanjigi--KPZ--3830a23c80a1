module

public import KPZErgodicity.Frozen.Main.MarkovEvolution.QuotientPathLaw
public import KPZErgodicity.Frozen.Main.MarkovEvolution.IsQuotientEvolution
public import KPZErgodicity.Main.State.QuotientReadouts
import KPZErgodicity.Frozen.Main.MarkovEvolution.ContinuousSliceEvolution
import KPZErgodicity.Frozen.AppendixC.Extension.SampleProbability
import KPZErgodicity.Frozen.AppendixC.Extension.ReadoutsMeasurable
import KPZErgodicity.AppendixC.MeasurableEvolution

/-! Continuous state paths for the continuous slice in `SHE-kernel`, `lm:SHE-MC`. -/

@[expose] public section

namespace KPZErgodicity

open MeasureTheory
open scoped NNReal

/-- `SHE-kernel`, `lm:SHE-MC`: an initial law supported on continuous classes
has a continuous physical state-path law whose coordinate classes have exactly
the original product path law for the given quotient evolution. -/
theorem exists_continuous_state_path_law
    {Ω : Type*} [MeasurableSpace Ω] (M : AppendixCExtension.SHEModel Ω)
    (S : QuotientEvolution Ω)
    (hgraph : ∀ ω st q q', is_quotient_evolution (M.green ω) st q q' ↔ S ω st q = q')
    (hmeas : ∀ st, Measurable (fun p : Ω × AppendixD.RadonQuotient => S p.1 st p.2))
    (ν : Measure AppendixD.RadonQuotient) (hν : IsProbabilityMeasure ν)
    (hc : ν continuousClasses = 1) :
    ∃ Q : Measure C(ℝ≥0, AppendixCExtension.State),
      IsProbabilityMeasure Q ∧
      Measure.map (fun p : C(ℝ≥0, AppendixCExtension.State) =>
        fun t => continuousStateClass (p t)) Q =
          quotientPathLaw M.probability ν S := by
  let := hν
  let : PolishSpace AppendixD.RadonQuotient := radon_state_spaces_borel_provider.1
  let : PolishSpace AppendixCExtension.State := AppendixCExtension.normalized_profile_polish.1
  let e := continuousStateClass
  have he : MeasurableEmbedding e :=
    continuous_continuousStateClass.measurableEmbedding injective_continuousStateClass
  -- Lift the initial law through the measurable embedding of continuous states.
  let μ : Measure AppendixCExtension.State := ν.comap e
  have hrange : ∀ᵐ q ∂ν, q ∈ Set.range e :=
    (mem_ae_iff_prob_eq_one he.measurableSet_range).mpr hc
  have hlift : Measure.map e μ = ν := by
    exact (he.map_comap ν).trans (Measure.restrict_eq_self_of_ae_mem hrange)
  have hμ : IsProbabilityMeasure μ := by
    constructor
    calc
      μ Set.univ = (Measure.map e μ) Set.univ := by
        rw [Measure.map_apply he.measurable MeasurableSet.univ, Set.preimage_univ]
      _ = ν Set.univ := congrArg (fun η => η Set.univ) hlift
      _ = 1 := measure_univ
  let := hμ
  -- Independent regular noise and lifted initial state transport to the original pair law.
  let := (AppendixCExtension.sample_probability M).2.1
  let p : AppendixCExtension.Sample M → Ω := Subtype.val
  have hp : Measurable p := measurable_subtype_coe
  have hsample : Measure.map p (AppendixCExtension.sampleProbability M) =
      M.probability := (AppendixCExtension.sample_probability M).2.2.1
  let b : AppendixCExtension.Sample M × AppendixCExtension.State →
      Ω × AppendixD.RadonQuotient := Prod.map p e
  have hb : Measurable b := hp.prodMap he.measurable
  have htransport :
      Measure.map b ((AppendixCExtension.sampleProbability M).prod μ) =
        M.probability.prod ν := by
    rw [← Measure.map_prod_map _ _ hp he.measurable, hsample, hlift]
  -- The direct inclusion of nonnegative times preserves the physical solution path.
  let i : ℝ≥0 → Set.Ici (0 : ℝ) := fun t => ⟨t, t.2⟩
  have hi : Continuous i := continuous_subtype_val.subtype_mk _
  let u : AppendixCExtension.Sample M × AppendixCExtension.State →
      C(ℝ≥0, AppendixCExtension.State) := fun z =>
    ⟨fun t => AppendixCExtension.sols M 0 (i t) z.1 z.2,
      (AppendixCExtension.continuous_sols M 0 z.1 z.2).comp hi⟩
  have hu : Measurable u := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro t
    exact ((AppendixCExtension.readouts_measurable M).1 0).2 (i t)
  -- Both coordinate path maps are measurable by their evaluations.
  let c : C(ℝ≥0, AppendixCExtension.State) → (ℝ≥0 → AppendixD.RadonQuotient) :=
    fun f t => e (f t)
  have hcmeas : Measurable c :=
    Measurable.of_eval (fun t => he.measurable.comp (ContinuousMap.measurable_eval t))
  let a : Ω × AppendixD.RadonQuotient → (ℝ≥0 → AppendixD.RadonQuotient) :=
    fun z t => S z.1 ⟨(0, t), t.2⟩ z.2
  have ha : Measurable a := Measurable.of_eval (fun t => hmeas ⟨(0, t), t.2⟩)
  -- The sealed slice identity identifies every time, including zero, for the same S.
  have hpointwise : c ∘ u = a ∘ b := by
    funext z t
    exact ((hgraph (p z.1) ⟨(0, t), t.2⟩ (e z.2) (e (u z t))).mp
      ((continuous_slice_evolution M z.1 0 (i t) z.2 (e (u z t))).mpr rfl)).symm
  -- Push forward the continuous physical paths and compose the two transports.
  refine ⟨Measure.map u ((AppendixCExtension.sampleProbability M).prod μ),
    inferInstance, ?_⟩
  change Measure.map c (Measure.map u ((AppendixCExtension.sampleProbability M).prod μ)) =
    Measure.map a (M.probability.prod ν)
  calc
    Measure.map c (Measure.map u ((AppendixCExtension.sampleProbability M).prod μ)) =
        Measure.map (c ∘ u) ((AppendixCExtension.sampleProbability M).prod μ) :=
      Measure.map_map hcmeas hu
    _ = Measure.map (a ∘ b) ((AppendixCExtension.sampleProbability M).prod μ) := by
      rw [hpointwise]
    _ = Measure.map a (Measure.map b ((AppendixCExtension.sampleProbability M).prod μ)) :=
      (Measure.map_map ha hb).symm
    _ = Measure.map a (M.probability.prod ν) := by rw [htransport]

end KPZErgodicity

end
