module

public import KPZErgodicity.Frozen.AppendixC.Extension.State
public import KPZErgodicity.AppendixC.Provider.Extension.ContinuousProfileValue
public import KPZErgodicity.State.NormalizedProfiles
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! Rational evaluations determine the Borel field of the normalized state in `sec:unique`. -/

@[expose] public section

namespace KPZErgodicity.AppendixCExtension

open MeasureTheory TopologicalSpace

/-- `sec:unique`: rational evaluations generate the normalized state's Borel field. -/
theorem state_borel_rational_evaluations :
    borel State =
      ⨆ q : ℚ, MeasurableSpace.comap
        (fun f : State => f.1.1 (q : ℝ)) (borel ℝ) := by
  let : PolishSpace State := normalized_profile_polish.1
  let e : State → ℚ → ℝ := fun f q => f.1.1 (q : ℝ)
  -- Continuous profiles are determined by their values on the dense rationals.
  have hc : Continuous e := continuous_pi fun _ =>
    continuous_profile_value_provider.comp
      (continuous_subtype_val.prodMk continuous_const)
  have hi : Function.Injective e := by
    intro f g h
    apply Subtype.ext
    apply Subtype.ext
    funext x
    exact Rat.denseRange_cast.induction_on x
      (isClosed_eq f.1.2.1 g.1.2.1) (fun q => congrFun h q)
  -- A continuous injection from a Polish space is a measurable embedding.
  have he := (hc.measurableEmbedding hi).comap_eq
  change MeasurableSpace.comap e inferInstance = borel State at he
  rw [← (BorelSpace.measurable_eq : Real.measurableSpace = borel ℝ)]
  simpa only [MeasurableSpace.pi, MeasurableSpace.comap_iSup,
    MeasurableSpace.comap_comp, Function.comp_def, e] using he.symm

/-- `sec:unique`: a state-valued readout is measurable exactly when its rational
profile evaluations are measurable, in the same ambient measurable space. -/
theorem measurable_state_iff {X : Type*} [mX : MeasurableSpace X] (F : X → State) :
    Measurable[mX] F ↔
      ∀ q : ℚ, Measurable[mX] (fun x => (F x).1.1 (q : ℝ)) := by
  simp only [measurable_iff_comap_le, BorelSpace.measurable_eq,
    state_borel_rational_evaluations, MeasurableSpace.comap_iSup,
    iSup_le_iff, MeasurableSpace.comap_comp, Function.comp_def]

end KPZErgodicity.AppendixCExtension
