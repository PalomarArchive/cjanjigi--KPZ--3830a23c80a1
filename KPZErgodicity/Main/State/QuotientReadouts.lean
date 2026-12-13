module

public import KPZErgodicity.Frozen.Main.StateSpaces.InstTopologicalSpaceRadonQuotient
public import KPZErgodicity.Frozen.Main.StateSpaces.InstMeasurableSpaceRadonQuotient
public import KPZErgodicity.Frozen.Main.StateSpaces.InstBorelSpaceRadonQuotient
public import KPZErgodicity.Frozen.Main.StateSpaces.InstTopologicalSpaceRadon
public import KPZErgodicity.Frozen.Main.StateSpaces.InstMeasurableSpaceRadon
public import KPZErgodicity.Frozen.Main.StateSpaces.InstBorelSpaceRadon
public import KPZErgodicity.Frozen.Main.StateSpaces.CemeteryClass
public import KPZErgodicity.Frozen.Main.StateSpaces.AllRadonZeroClass
public import KPZErgodicity.Frozen.Main.StateSpaces.RadonState
public import KPZErgodicity.Frozen.Main.StateSpaces.NonexplosiveClasses
public import KPZErgodicity.Frozen.Main.StateSpaces.ContinuousStateClass
public import KPZErgodicity.Frozen.Main.StateSpaces.ContinuousClasses
public import KPZErgodicity.Frozen.Main.StateSpaces.HeightProfile
public import KPZErgodicity.Frozen.Main.StateSpaces.InstTopologicalSpaceHeightProfile
public import KPZErgodicity.Frozen.Main.StateSpaces.InstMeasurableSpaceHeightProfile
public import KPZErgodicity.Frozen.Main.StateSpaces.InstBorelSpaceHeightProfile
public import KPZErgodicity.Frozen.Main.StateSpaces.HeightState
public import KPZErgodicity.Frozen.Main.StateSpaces.ExpHeightProfile
public import KPZErgodicity.Frozen.Main.StateSpaces.LogDensityProfile
public import KPZErgodicity.Frozen.Main.StateSpaces.ExpHeightState
public import KPZErgodicity.Frozen.Main.StateSpaces.LogDensityState
public import KPZErgodicity.Frozen.Main.StateSpaces.NormalizeHeight

public import KPZErgodicity.Frozen.AppendixD.Cemetery
public import KPZErgodicity.Frozen.AppendixD.RadonQuotientTopology
public import KPZErgodicity.Frozen.AppendixD.AllRadonQuotient
public import KPZErgodicity.Frozen.AppendixD.AllQuotientProjection
public import KPZErgodicity.Frozen.AppendixD.ZeroRadon
public import KPZErgodicity.Frozen.AppendixD.PositiveContinuousDensityClass
public import KPZErgodicity.Frozen.AppendixC.Extension.Normalize
public import KPZErgodicity.Frozen.AppendixC.Extension.Density
public import GreensCDRP.Frozen.Assumptions.ICM
public import GreensCDRP.Topology.CKPZ.ExpLog
public import KPZErgodicity.Main.State.QuotientReadoutsAux
public import KPZErgodicity.AppendixD.Provider.PositiveContinuousDensityBorel
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Measure.Support

@[expose] public section

/-! # States modulo multiplication and heights modulo addition

Provider proofs for the approved state-space statements. Source: KPZ resubmission,
SHA-256 48e06978df2a1443039e5c79f1173d34ca79ca68ba763907daafe39afadb9426;
`MP509`, `Radon509`, `CICM`, `def:tICP`, `Sst`, and `sec:KPZer`.
The full-support quotient and the separate all-Radon quotient are the sealed
Appendix D carriers. Only the former, with its single cemetery, is a state space.
The continuous slice is exactly AppendixCExtension.State. Compact-test
normalization supplies the Borel section and Gaussian tests detect admissibility.
Profile exp/log maps reuse GreensCDRP.expCKPZ and GreensCDRP.logCICM.
There are no additional errata or open mathematical questions in this file.
-/

namespace KPZErgodicity

open MeasureTheory
open scoped ENNReal Topology


example : instTopologicalSpaceRadonQuotient = AppendixD.radonQuotientTopology := rfl


example : instMeasurableSpaceRadonQuotient = borel AppendixD.RadonQuotient := rfl



example : instTopologicalSpaceRadon = AppendixD.radonTopology := rfl


example : instMeasurableSpaceRadon = borel AppendixD.Radon := rfl



example : cemeteryClass = AppendixD.quotientProjection AppendixD.cemetery := rfl


example : allRadonZeroClass = AppendixD.allQuotientProjection AppendixD.zeroRadon := rfl


example (μ : Measure ℝ) : radonState μ = (by
    classical
    exact if h : IsFiniteMeasureOnCompacts μ ∧ μ.support = Set.univ then
      Sum.inl ⟨⟨μ, h.1⟩, h.2⟩ else AppendixD.cemetery) := rfl


example (q : AppendixD.RadonQuotient) : q ∈ nonexplosiveClasses ↔
    ∃ μ : AppendixD.FullSupportMeasure,
      μ.1.1 ∈ GreensCDRP.icm ∧ AppendixD.quotientProjection (Sum.inl μ) = q := Iff.rfl


example (f : AppendixCExtension.State) : continuousStateClass f =
    AppendixD.quotientProjection (radonState
      (volume.withDensity (fun x => ENNReal.ofReal (f.1.1 x)))) := rfl


example (q : AppendixD.RadonQuotient) : q ∈ continuousClasses ↔
    ∃ f : AppendixCExtension.State, continuousStateClass f = q := Iff.rfl


example : HeightProfile = ↥GreensCDRP.ckpz := rfl


example : instTopologicalSpaceHeightProfile = GreensCDRP.ckpzTopology := rfl


example : instMeasurableSpaceHeightProfile = borel HeightProfile := rfl



example : HeightState = {h : ↥GreensCDRP.ckpz // h.1 0 = 0} := rfl


example (h : HeightProfile) (x : ℝ) :
    (expHeightProfile h).1 x = Real.exp (h.1 x) := rfl


example (f : AppendixCExtension.Profile) (x : ℝ) :
    (logDensityProfile f).1 x = Real.log (f.1 x) := rfl


example (h : HeightState) (x : ℝ) :
    (expHeightState h).1.1 x = Real.exp (h.1.1 x) := rfl


example (f : AppendixCExtension.State) (x : ℝ) :
    (logDensityState f).1.1 x = Real.log (f.1.1 x) := rfl


example (h : HeightProfile) (x : ℝ) :
    (normalizeHeight h).1.1 x = h.1 x - h.1 0 := by
  change Real.log (Real.exp (h.1 x) / Real.exp (h.1 0)) = _
  rw [Real.log_div (Real.exp_ne_zero _) (Real.exp_ne_zero _), Real.log_exp, Real.log_exp]

/-! ### Compact-test normalization and the continuous density slice -/

/-- `CICM`: a density in the continuous carrier always enters the measure component. -/
theorem radonState_density (f : AppendixCExtension.Profile) :
    radonState (AppendixCExtension.density f) = Sum.inl (QuotientReadouts.densityMeasure f) := by
  unfold radonState
  rw [dite_eq_left (QuotientReadouts.density_radon f)]
  rfl

/-- `CICM`: the normalized continuous slice maps continuously into Radon classes. -/
theorem continuous_continuousStateClass : Continuous continuousStateClass := by
  let : TopologicalSpace AppendixD.FullSupportMeasure := AppendixD.fullSupportTopology
  -- First forget the finer Gaussian topology, then project to the scaling quotient.
  have hd := QuotientReadouts.continuous_densityMeasure.comp
    (continuous_subtype_val : Continuous (Subtype.val : AppendixCExtension.State →
      AppendixCExtension.Profile))
  have hi : Continuous[AppendixD.fullSupportTopology, instTopologicalSpaceRadon]
      (Sum.inl : AppendixD.FullSupportMeasure → AppendixD.Radon) := continuous_inl
  have hp : Continuous AppendixD.quotientProjection := continuous_coinduced_rng
  have heq : continuousStateClass = fun f : AppendixCExtension.State =>
      AppendixD.quotientProjection (Sum.inl (QuotientReadouts.densityMeasure f.1)) := by
    funext f
    exact congrArg AppendixD.quotientProjection (radonState_density f.1)
  rw [heq]
  exact hp.comp (hi.comp hd)

/-- `CICM`: normalization at zero makes the continuous density representative unique. -/
theorem injective_continuousStateClass : Function.Injective continuousStateClass := by
  intro f g h
  -- Equality of quotient classes supplies one positive scaling constant.
  have hq : AppendixD.quotientProjection (Sum.inl (QuotientReadouts.densityMeasure f.1)) =
      AppendixD.quotientProjection (Sum.inl (QuotientReadouts.densityMeasure g.1)) := by
    simpa only [continuousStateClass, radonState_density] using h
  obtain ⟨c, hc, hμ⟩ := Quotient.exact hq
  have hfg := QuotientReadouts.density_scaling f.1 g.1 c hc hμ
  -- The pinned value at zero forces the scaling constant to be one.
  have hc1 : (c : ℝ) = 1 := by
    have h0 := hfg 0
    rw [f.2, g.2, mul_one] at h0
    exact h0.symm
  apply Subtype.ext
  apply Subtype.ext
  funext x
  simpa only [hc1, one_mul] using hfg x

/-- `def:tICP`, `CICM`: every continuous class has a Gaussian-integrable representative. -/
theorem continuousClasses_subset_nonexplosiveClasses : continuousClasses ⊆ nonexplosiveClasses := by
  rintro q ⟨f, rfl⟩
  refine ⟨QuotientReadouts.densityMeasure f.1, GreensCDRP.cicm_withDensity_mem_icm f.1, ?_⟩
  exact (congrArg AppendixD.quotientProjection (radonState_density f.1)).symm

/-- `CICM`: the continuous slice never represents the isolated cemetery. -/
theorem continuousStateClass_ne_cemeteryClass (f : AppendixCExtension.State) :
    continuousStateClass f ≠ cemeteryClass := by
  intro h
  rw [continuousStateClass, radonState_density] at h
  exact Quotient.exact h

/-- `Radon509`: a Borel section chooses representatives without changing their classes. -/
theorem exists_borel_radon_section_provider :
    ∃ σ : AppendixD.RadonQuotient → AppendixD.Radon,
      Measurable σ ∧ Function.RightInverse σ AppendixD.quotientProjection := by
  obtain ⟨φ, hφ⟩ := AppendixD.exists_quotient_test_family_provider
  -- Normalize by the first positive compact test, using the Appendix D closed slice.
  let e := Measure.normalizationHomeomorph ⟨φ, hφ⟩
  refine ⟨fun q => (e q).1, (continuous_subtype_val.comp e.continuous).measurable, ?_⟩
  intro q
  exact e.symm_apply_apply q

/-- `Radon509`, `def:tICP`, `CICM`: the quotient is Polish and the two support classes are Borel. -/
theorem radon_state_spaces_borel_provider :
    PolishSpace AppendixD.RadonQuotient ∧
      MeasurableSet nonexplosiveClasses ∧ MeasurableSet continuousClasses ∧
      @MeasurableSet AppendixD.PositiveRadonMeasure
        (@borel AppendixD.PositiveRadonMeasure AppendixD.vagueTopology)
        AppendixD.positiveContinuousDensityClass := by
  obtain ⟨φ, hφ⟩ := AppendixD.exists_quotient_test_family_provider
  have hpolish : PolishSpace AppendixD.RadonQuotient :=
    (Measure.quotient_polish_and_pullback_metric ⟨φ, hφ⟩).1
  let : PolishSpace AppendixD.RadonQuotient := hpolish
  let : PolishSpace AppendixCExtension.State := AppendixCExtension.normalized_profile_polish.1
  refine ⟨hpolish, ?_, ?_, AppendixD.positive_continuous_density_borel_provider⟩
  · -- A class is admissible exactly when its compact-test-normalized representative is.
    let e := Measure.normalizationHomeomorph ⟨φ, hφ⟩
    let A : Set AppendixD.Radon := Sum.inl '' {μ : AppendixD.FullSupportMeasure |
      μ.1.1 ∈ GreensCDRP.icm}
    have hA : MeasurableSet A := by
      let : TopologicalSpace AppendixD.FullSupportMeasure := AppendixD.fullSupportTopology
      let : MeasurableSpace AppendixD.FullSupportMeasure := borel AppendixD.FullSupportMeasure
      let : BorelSpace AppendixD.FullSupportMeasure := ⟨rfl⟩
      exact (Topology.IsClosedEmbedding.inl.measurableEmbedding).measurableSet_image.mpr
        QuotientReadouts.measurableSet_nonexplosive_measures
    have heq : nonexplosiveClasses = (fun q => (e q).1) ⁻¹' A := by
      ext q
      constructor
      · rintro ⟨μ, hμ, rfl⟩
        refine ⟨Measure.normalizeMeasure ⟨φ, hφ⟩ μ, ?_, rfl⟩
        exact (QuotientReadouts.icm_smul_iff μ.1.1 _
          (Real.toNNReal_pos.mpr (inv_pos.mpr (Measure.first_testIntegral_pos ⟨φ, hφ⟩ μ)))).mpr hμ
      · rintro ⟨μ, hμ, he⟩
        refine ⟨μ, hμ, ?_⟩
        rw [he]
        exact e.symm_apply_apply q
    rw [heq]
    exact hA.preimage (continuous_subtype_val.comp e.continuous).measurable
  · -- The injective continuous map from the Polish pinned slice has Borel image.
    exact (continuous_continuousStateClass.measurableEmbedding
      injective_continuousStateClass).measurableSet_range

/-- `CICM`: the normalized continuous slice embeds faithfully and has no cemetery image. -/
theorem continuous_state_class_embedding_provider :
    Function.Injective continuousStateClass ∧ Measurable continuousStateClass ∧
      Continuous continuousStateClass ∧
      continuousClasses ⊆ nonexplosiveClasses ∧
      ∀ f : AppendixCExtension.State, continuousStateClass f ≠ cemeteryClass := by
  exact ⟨injective_continuousStateClass, continuous_continuousStateClass.measurable,
    continuous_continuousStateClass, continuousClasses_subset_nonexplosiveClasses,
    continuousStateClass_ne_cemeteryClass⟩

/-! ### `sec:KPZer`: exp/log on the finer pinned topologies -/

/-- `sec:KPZer`: exp and log are inverse continuous maps on profiles and on pinned states. -/
theorem exp_log_homeomorphisms_provider :
    Function.LeftInverse logDensityProfile expHeightProfile ∧
      Function.RightInverse logDensityProfile expHeightProfile ∧
      Continuous expHeightProfile ∧ Continuous logDensityProfile ∧
      Function.LeftInverse logDensityState expHeightState ∧
      Function.RightInverse logDensityState expHeightState ∧
      Continuous expHeightState ∧ Continuous logDensityState := by
  -- Reuse the companion's exponential/logarithm homeomorphism on full profiles.
  have hleft : Function.LeftInverse logDensityProfile expHeightProfile :=
    GreensCDRP.logCICM_expCKPZ
  have hright : Function.RightInverse logDensityProfile expHeightProfile :=
    GreensCDRP.expCKPZ_logCICM
  have hexp : Continuous expHeightProfile := GreensCDRP.continuous_expCKPZ
  have hlog : Continuous logDensityProfile := GreensCDRP.continuous_logCICM
  refine ⟨hleft, hright, hexp, hlog, ?_, ?_, ?_, ?_⟩
  -- The zero/one pinning is preserved by the same pointwise inverse identities.
  · intro h
    exact Subtype.ext (hleft h.1)
  · intro f
    exact Subtype.ext (hright f.1)
  · exact (hexp.comp continuous_subtype_val).subtype_mk _
  · exact (hlog.comp continuous_subtype_val).subtype_mk _

end KPZErgodicity

end
