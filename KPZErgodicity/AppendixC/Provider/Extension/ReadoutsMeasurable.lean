module

public import KPZErgodicity.Frozen.AppendixC.Extension.ShiftSample
public import KPZErgodicity.Frozen.AppendixC.Extension.Sols
public import KPZErgodicity.Frozen.AppendixC.Extension.JointS
import KPZErgodicity.AppendixC.Provider.Extension.PhysicalSolutionMeasurable
import KPZErgodicity.State.ProfileBorelCoordinates
public import KPZErgodicity.AppendixC.FieldCarriers

/-! Measurable normalized-state and joint-path readouts for `app:extend`. -/

@[expose] public section

namespace KPZErgodicity.AppendixCExtension

open MeasureTheory Filter
open scoped ENNReal Topology

/-- `thm:rnreg`, `thm:jcont`, `lem:uniq`: physical coordinates give measurable
normalized states and joint paths on the regular sample domain. -/
theorem readouts_measurable_provider {Ω : Type*} [MeasurableSpace Ω] (M : SHEModel Ω) :
    (∀ S, Measurable (jointS M S) ∧ ∀ t : Set.Ici S,
      Measurable (fun z : Sample M × State => sols M S t z.1 z.2)) ∧
    ∀ u, Measurable (shiftSample M u) := by
  constructor
  · intro S
    -- Restrict physical evaluations to regular samples and normalized initial states.
    have hphysical (t : Set.Ici S) (x : ℝ) :
        Measurable (fun z : Sample M × State =>
          (physicalSolution M S t z.1.1 z.2.1 x).toReal) := by
      exact (physical_solution_measurable_provider M S |>.comp
        ((measurable_fst.subtype_coe).prodMk
          (((continuous_subtype_val.measurable :
            Measurable (fun f : State => f.1)).comp measurable_snd).prodMk
              (measurable_const.prodMk measurable_const)))).ennreal_toReal
    have hsols (t : Set.Ici S) :
        Measurable (fun z : Sample M × State => sols M S t z.1 z.2) := by
      -- Rational evaluations generate the normalized state Borel field.
      apply (measurable_state_iff _).mpr
      intro q
      exact ((hphysical t (q : ℝ)).div (hphysical t 0))
    have hBS : Measurable (fun z : Sample M × State => bS M S z.1 z.2) := by
      -- Continuous cocycle paths are measurable through their logarithmic coordinates.
      apply ContinuousMap.measurable_iff_eval.mpr
      intro q
      exact (hphysical ⟨q.1.2.2.1, q.2.2⟩ q.1.2.2.2).log.sub
        (hphysical ⟨q.1.1, q.2.1⟩ q.1.2.1).log
    have hCo : Measurable (fun z : Sample M × State => coSheS M S z.1.1) := by
      -- The Green component retains the same sample as the cocycle component.
      apply ContinuousMap.measurable_iff_eval.mpr
      intro q
      exact ((ContinuousMap.measurable_eval (⟨q.1, q.2.2.le⟩, (1 : ℝ))).comp
        (M.rnField.1.comp measurable_fst.subtype_coe)).const_mul _
    exact ⟨hCo.prodMk hBS, hsols⟩
  · intro u
    -- Each noise automorphism restricts measurably to the guarded subtype.
    exact ((M.noiseShift u).measurable.comp measurable_subtype_coe).subtype_mk

end KPZErgodicity.AppendixCExtension

end
