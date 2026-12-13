module

public import KPZErgodicity.AppendixC.Provider.Extension.ReadoutsMeasurable
public import KPZErgodicity.State.NormalizedProfiles

/-! Measurable joint evolution and continuous normalized state paths for `app:extend`. -/

@[expose] public section

namespace KPZErgodicity.AppendixCExtension

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

/-- `app:extend`: normalized physical solution paths are continuous. -/
theorem continuous_sols {Ω : Type*} [MeasurableSpace Ω] (M : SHEModel Ω) (S : ℝ)
    (ω : Sample M) (f : State) : Continuous (fun t : Set.Ici S => sols M S t ω f) :=
  normalized_profile_polish.2.comp (ω.2 S f.1).continuous

/-- `app:extend`: the joint Green and cocycle readout is measurable. -/
theorem measurable_jointS {Ω : Type*} [MeasurableSpace Ω] (M : SHEModel Ω) (S : ℝ) :
    Measurable (jointS M S) := (readouts_measurable_provider M).1 S |>.1

/-- `lm:SHE-MC`: elapsed time and the initialized sample jointly give a measurable state. -/
theorem measurable_sols {Ω : Type*} [MeasurableSpace Ω] (M : SHEModel Ω) (S : ℝ) :
    Measurable (fun q : ℝ≥0 × (Sample M × State) =>
      sols M S ⟨S + (q.1 : ℝ), le_add_of_nonneg_right q.1.2⟩ q.2.1 q.2.2) := by
  let : PolishSpace State := normalized_profile_polish.1
  let : LocallyCompactSpace (Set.Ici S) := isClosed_Ici.locallyCompactSpace
  -- Fixed-time measurability gives a measurable continuous-path readout.
  have hpath : Measurable (fun z : Sample M × State =>
      (⟨fun t => sols M S t z.1 z.2, continuous_sols M S z.1 z.2⟩ :
        C(Set.Ici S, State))) := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro t
    exact (readouts_measurable_provider M).1 S |>.2 t
  -- Evaluate the path at the continuous elapsed-time coordinate.
  have htime : Continuous (fun t : ℝ≥0 =>
      (⟨S + (t : ℝ), le_add_of_nonneg_right t.2⟩ : Set.Ici S)) :=
    (continuous_const.add continuous_subtype_val).subtype_mk _
  exact continuous_eval.measurable.comp
    ((hpath.comp measurable_snd).prodMk (htime.measurable.comp measurable_fst))

end KPZErgodicity.AppendixCExtension
