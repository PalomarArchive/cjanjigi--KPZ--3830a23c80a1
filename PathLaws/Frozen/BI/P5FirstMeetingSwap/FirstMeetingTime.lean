module

public import Mathlib.Probability.Process.HittingTime
public import Mathlib.Topology.ContinuousMap.Basic

@[expose] public section

open MeasureTheory

open scoped NNReal

namespace PathLaws

noncomputable def firstMeetingTime (T : ℝ≥0)
    (w : Fin 2 → C(Set.Iic T, ℝ)) : ℝ≥0 :=
  hittingBtwn
    (fun u z => z 1 ⟨min u T, min_le_right u T⟩ -
      z 0 ⟨min u T, min_le_right u T⟩) {0} 0 T w

end PathLaws

end
