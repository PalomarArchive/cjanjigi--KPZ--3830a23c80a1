module

public import KPZErgodicity.Main.Evolution.SheEvolutionFullSupport
public import KPZErgodicity.Main.State.QuotientReadouts
public import KPZErgodicity.Frozen.Main.MarkovEvolution.IsQuotientEvolution
public import KPZErgodicity.Frozen.Main.MarkovEvolution.QuotientPathLaw
public import GreensCDRP.Frozen.Convergence.JointContinuity
public import GreensCDRP.Topology.ICM.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

@[expose] public section

/-! Continuous quotient paths for nonexplosive initial laws in `SHE-kernel`,
`lm:SHE-MC`. The closed-time measure evolution includes the initial time. -/

namespace KPZErgodicity

open MeasureTheory
open scoped ENNReal NNReal Topology CompactlySupported

private theorem quotient_path_continuous_ae
    {Ω : Type*} [MeasurableSpace Ω] (M : AppendixCExtension.SHEModel Ω)
    (S : QuotientEvolution Ω)
    (hgraph : ∀ ω st q q', is_quotient_evolution (M.green ω) st q q' ↔ S ω st q = q') :
    ∀ᵐ ω ∂M.probability, ∀ q ∈ nonexplosiveClasses,
      Continuous (fun t : ℝ≥0 => S ω ⟨(0, t), t.2⟩ q) := by
  let := M.isProbability
  -- One event supplies both closed-time continuity and strict-time full support.
  filter_upwards [GreensCDRP.superposition_joint_continuous_ae
    Ω M.probability M.noise M.whiteNoise M.green M.rnField,
    she_evolution_full_support_ae M] with ω hω hsupp
  intro q hq
  obtain ⟨μ, hμ, hμq⟩ := hq
  let tM : TopologicalSpace ↥GreensCDRP.icm := TopologicalSpace.induced
    (fun m : ↥GreensCDRP.icm =>
      (⟨m.1, Or.inl m.2⟩ : ↥(GreensCDRP.icm ∪ {0}))) GreensCDRP.icmTopology
  let : TopologicalSpace ↥GreensCDRP.icm := tM
  let : TopologicalSpace ↥(GreensCDRP.icm ∪ {0}) := GreensCDRP.icmTopology
  let : TopologicalSpace AppendixD.FullSupportMeasure := AppendixD.fullSupportTopology
  obtain ⟨F, G, hFG, hF, _⟩ := hω.2.2.1
  -- Keep this full-support representative for the entire nonnegative time axis.
  let μ₀ : ↥GreensCDRP.icm := ⟨μ.1.1, hμ⟩
  let st (t : ℝ≥0) : ForwardTimes := ⟨(0, t), t.2⟩
  let ζ (t : ℝ≥0) : ↥GreensCDRP.icm := F (1, μ₀, st t)
  have hst : Continuous st :=
    (continuous_const.prodMk continuous_subtype_val).subtype_mk _
  have hζ : Continuous ζ :=
    hF.comp (continuous_const.prodMk (continuous_const.prodMk hst))
  have hmeasure (t : ℝ≥0) :
      (ζ t).1 = sheEvolution (M.green ω) t 0 t.2 μ.1.1 :=
    (hFG (1, μ₀, st t)).1
  have hsupport (t : ℝ≥0) : (ζ t).1.support = Set.univ := by
    rw [hmeasure]
    by_cases ht : 0 < (t : ℝ)
    · exact hsupp μ 0 t ht
    · simpa only [sheEvolution, GreensCDRP.initialMeasureEvolution, ht, dite_false]
        using μ.2
  let η (t : ℝ≥0) : AppendixD.FullSupportMeasure :=
    ⟨⟨(ζ t).1, GreensCDRP.isFiniteMeasureOnCompacts_of_mem_icm_union_zero
      (Or.inl (ζ t).2)⟩, hsupport t⟩
  -- Compact tests forget the finer ICM topology and give vague continuity.
  have hinclude : Continuous[tM, GreensCDRP.icmTopology]
      (fun m : ↥GreensCDRP.icm =>
        (⟨m.1, Or.inl m.2⟩ : ↥(GreensCDRP.icm ∪ {0}))) :=
    continuous_induced_dom
  have hη : Continuous[inferInstance, AppendixD.fullSupportTopology] η := by
    apply continuous_induced_rng.mpr
    apply continuous_iInf_rng.mpr
    intro ψ
    apply continuous_induced_rng.mpr
    exact (GreensCDRP.continuous_icm_test
      ⟨ψ, ψ.continuous, ψ.hasCompactSupport⟩).comp (hinclude.comp hζ)
  have hinl : Continuous[AppendixD.fullSupportTopology, instTopologicalSpaceRadon]
      (Sum.inl : AppendixD.FullSupportMeasure → AppendixD.Radon) := continuous_inl
  have hprojection : Continuous AppendixD.quotientProjection := continuous_coinduced_rng
  have hpath := hprojection.comp (hinl.comp hη)
  -- The graph computes the literal action from the original representative.
  have heq (t : ℝ≥0) : S ω (st t) q =
      AppendixD.quotientProjection (Sum.inl (η t)) := by
    apply (hgraph ω (st t) q _).mp
    refine ⟨Sum.inl μ, hμq, ?_⟩
    have hstate : radonState (sheEvolution (M.green ω) t 0 t.2 μ.1.1) =
        Sum.inl (η t) := by
      rw [← hmeasure]
      unfold radonState
      rw [dite_eq_left ⟨(η t).1.2, hsupport t⟩]
    exact congrArg AppendixD.quotientProjection hstate
  exact hpath.congr (fun t => (heq t).symm)

/-- `SHE-kernel`, `lm:SHE-MC`: every nonexplosive initial probability law has a
continuous-path law whose coordinate law is the given quotient evolution law. -/
theorem exists_nonexplosive_quotient_path_law
    {Ω : Type*} [MeasurableSpace Ω] (M : AppendixCExtension.SHEModel Ω)
    (S : QuotientEvolution Ω)
    (hgraph : ∀ ω st q q', is_quotient_evolution (M.green ω) st q q' ↔ S ω st q = q')
    (hmeas : ∀ st, Measurable (fun p : Ω × AppendixD.RadonQuotient => S p.1 st p.2))
    (ν : Measure AppendixD.RadonQuotient) (hν : IsProbabilityMeasure ν)
    (hc : ν nonexplosiveClasses = 1) :
    ∃ Q : Measure C(ℝ≥0, AppendixD.RadonQuotient),
      IsProbabilityMeasure Q ∧
      Measure.map (fun p : C(ℝ≥0, AppendixD.RadonQuotient) =>
        fun t => p t) Q = quotientPathLaw M.probability ν S := by
  let := M.isProbability
  let : IsProbabilityMeasure ν := hν
  let : PolishSpace AppendixD.RadonQuotient := radon_state_spaces_borel_provider.1
  -- Remove a measurable null hull to obtain a measurable full noise event.
  let A : Set Ω := {ω | ∀ q ∈ nonexplosiveClasses,
    Continuous (fun t : ℝ≥0 => S ω ⟨(0, t), t.2⟩ q)}
  have hA : A ∈ ae M.probability := quotient_path_continuous_ae M S hgraph
  let E : Set Ω := (toMeasurable M.probability Aᶜ)ᶜ
  have hE : MeasurableSet E := (measurableSet_toMeasurable _ _).compl
  have hEA : E ⊆ A := Set.compl_subset_comm.mpr (subset_toMeasurable _ _)
  have hEae : E ∈ ae M.probability := by
    rw [mem_ae_iff]
    change M.probability ((toMeasurable M.probability Aᶜ)ᶜ)ᶜ = 0
    rw [compl_compl, measure_toMeasurable]
    exact mem_ae_iff.mp hA
  have hEone : M.probability E = 1 := (mem_ae_iff_prob_eq_one hE).mp hEae
  -- Restrict the original product to its measurable full subset by comap.
  let B : Set (Ω × AppendixD.RadonQuotient) := E ×ˢ nonexplosiveClasses
  have hB : MeasurableSet B := hE.prod radon_state_spaces_borel_provider.2.1
  have hBone : (M.probability.prod ν) B = 1 := by
    rw [Measure.prod_prod, hEone, hc, one_mul]
  have hBae : B ∈ ae (M.probability.prod ν) :=
    (mem_ae_iff_prob_eq_one hB).mpr hBone
  let R : Measure B := (M.probability.prod ν).comap Subtype.val
  have hmapR : Measure.map (Subtype.val : B → Ω × AppendixD.RadonQuotient) R =
      M.probability.prod ν := by
    rw [(MeasurableEmbedding.subtype_coe hB).map_comap, Subtype.range_coe]
    exact Measure.restrict_eq_self_of_ae_mem hBae
  have hR : IsProbabilityMeasure R := by
    constructor
    rw [(MeasurableEmbedding.subtype_coe hB).comap_apply, Set.image_univ,
      Subtype.range_coe]
    exact hBone
  let : IsProbabilityMeasure R := hR
  -- Every pair in this subset defines the literal continuous quotient path.
  let Φ : B → C(ℝ≥0, AppendixD.RadonQuotient) := fun p =>
    ⟨fun t => S p.1.1 ⟨(0, t), t.2⟩ p.1.2, hEA p.2.1 p.1.2 p.2.2⟩
  have hΦ : Measurable Φ := ContinuousMap.measurable_iff_eval.mpr fun t =>
    (hmeas ⟨(0, t), t.2⟩).comp measurable_subtype_coe
  have hforget : Measurable (fun p : C(ℝ≥0, AppendixD.RadonQuotient) =>
      fun t => p t) := Measurable.of_eval (fun t => ContinuousMap.measurable_eval t)
  let Ψ : Ω × AppendixD.RadonQuotient → ℝ≥0 → AppendixD.RadonQuotient :=
    fun p t => S p.1 ⟨(0, t), t.2⟩ p.2
  have hΨ : Measurable Ψ := Measurable.of_eval (fun t => hmeas ⟨(0, t), t.2⟩)
  refine ⟨Measure.map Φ R, ?_, ?_⟩
  · exact (Measure.isProbabilityMeasure_map_iff hΦ.aemeasurable).mpr hR
  · -- Composing the two readouts restores exactly the original product law.
    rw [Measure.map_map hforget hΦ]
    change Measure.map (Ψ ∘ Subtype.val) R = Measure.map Ψ (M.probability.prod ν)
    rw [← Measure.map_map hΨ measurable_subtype_coe, hmapR]

end KPZErgodicity

end
