module

public import KPZErgodicity.Frozen.Main.StateSpaces.RadonState
public import KPZErgodicity.Main.State.MeasurableRadonBranch
public import KPZErgodicity.AppendixD.Provider.ExistsQuotientTestFamily
public import KPZErgodicity.General.Radon.VagueMetric

@[expose] public section

namespace KPZErgodicity

open MeasureTheory
open scoped ENNReal CompactlySupported

/-- `sec:quotient`, `Sst`: conversion from the evaluation sigma field on measures
to the Borel Radon state space is measurable, with failure sent to the cemetery. -/
theorem measurable_radonState : Measurable radonState := by
  classical
  let s : Set (Measure ℝ) :=
    {μ | IsFiniteMeasureOnCompacts μ ∧ μ.support = Set.univ}
  have hs : MeasurableSet s := measurableSet_radon_fullSupport_branch measurable_id
  -- On the successful branch, retain the actual measure and its certificate.
  let ν : s → AppendixD.PositiveRadonMeasure := fun μ => ⟨μ.1, μ.2.1⟩
  let : TopologicalSpace AppendixD.PositiveRadonMeasure := AppendixD.vagueTopology
  let : MeasurableSpace AppendixD.PositiveRadonMeasure :=
    borel AppendixD.PositiveRadonMeasure
  let : BorelSpace AppendixD.PositiveRadonMeasure := ⟨rfl⟩
  -- A signed compact test is integrated as the difference of its two parts.
  have htest (ψ : C_c(ℝ, ℝ)) :
      Measurable (fun μ : s => (AppendixD.testIntegral (ν μ) ψ).1) := by
    have hpos := (Measure.measurable_lintegral ψ.continuous.measurable.ennreal_ofReal).comp
      (measurable_subtype_coe : Measurable (Subtype.val : s → Measure ℝ))
    have hneg := (Measure.measurable_lintegral
      ψ.continuous.measurable.neg.ennreal_ofReal).comp
      (measurable_subtype_coe : Measurable (Subtype.val : s → Measure ℝ))
    have heq (μ : s) : (AppendixD.testIntegral (ν μ) ψ).1 =
        (∫⁻ x, ENNReal.ofReal (ψ x) ∂μ.1).toReal -
          (∫⁻ x, ENNReal.ofReal (-ψ x) ∂μ.1).toReal := by
      rw [(AppendixD.testIntegral (ν μ) ψ).2.2]
      exact integral_eq_lintegral_pos_part_sub_lintegral_neg_part
        (AppendixD.testIntegral (ν μ) ψ).2.1
    simp_rw [heq]
    convert hpos.ennreal_toReal.sub hneg.ennreal_toReal using 1
    ext μ
    simp only [Pi.sub_apply, Function.comp_apply, Pi.neg_apply,
      CompactlySupportedContinuousMap.coe_toContinuousMap]
  -- The sealed countable family generates exactly the frozen vague Borel sets.
  obtain ⟨φ, hφ⟩ := AppendixD.exists_quotient_test_family_provider
  have hν : Measurable ν := by
    change @Measurable s AppendixD.PositiveRadonMeasure _
      (@borel AppendixD.PositiveRadonMeasure AppendixD.vagueTopology) ν
    rw [(KPZErgodicity.Measure.vague_complete_metric ⟨φ, hφ⟩).2.2,
      measurable_iff_le_map]
    exact iSup_le fun j => (measurable_comap_iff.mpr (htest (φ j))).le_map
  -- The full-support topology is induced from the vague topology.
  let : TopologicalSpace AppendixD.FullSupportMeasure := AppendixD.fullSupportTopology
  let : MeasurableSpace AppendixD.FullSupportMeasure :=
    inferInstanceAs (MeasurableSpace {μ : AppendixD.PositiveRadonMeasure //
      μ.1.support = Set.univ})
  let : BorelSpace AppendixD.FullSupportMeasure := Subtype.borelSpace _
  have hfull : Measurable (fun μ : s =>
      (⟨ν μ, μ.2.2⟩ : AppendixD.FullSupportMeasure)) := hν.subtype_mk
  have hinl : Continuous (Sum.inl : AppendixD.FullSupportMeasure → AppendixD.Radon) :=
    continuous_inl
  have hsuccess : Measurable (fun μ : s =>
      (Sum.inl ⟨ν μ, μ.2.2⟩ : AppendixD.Radon)) := hinl.measurable.comp hfull
  -- Assemble the successful branch and the constant cemetery branch.
  exact hsuccess.dite (measurable_const (a := AppendixD.cemetery)) hs

end KPZErgodicity

end
