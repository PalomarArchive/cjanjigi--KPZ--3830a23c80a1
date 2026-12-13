module

public import PathLaws.Frozen.BI.P5FirstMeetingSwap.FirstMeetingTime
public import PathLaws.Frozen.BI.P5FirstMeetingSwap.CollisionSuffixSwap
public import PathLaws.Frozen.BI.P3ClosedSetHit.HittingBtwnMemOfLtOfIsClosed

@[expose] public section

open MeasureTheory

open scoped NNReal

namespace PathLaws

noncomputable def firstMeetingSwap (T : ℝ≥0)
    (w : Fin 2 → C(Set.Iic T, ℝ)) : Fin 2 → C(Set.Iic T, ℝ) := by
  classical
  have hcap : firstMeetingTime T w ≤ T := hittingBtwn_le w
  exact if hlt : firstMeetingTime T w < T then
    collisionSuffixSwap T ⟨firstMeetingTime T w, hcap⟩ w (by
      have hc (i : Fin 2) :
          Continuous (fun u : ℝ≥0 => w i ⟨min u T, min_le_right u T⟩) :=
        (w i).continuous.comp
          ((continuous_id.min continuous_const).subtype_mk _)
      have hhit := hittingBtwn_mem_of_lt_of_isClosed_provider
        (fun u (z : Fin 2 → C(Set.Iic T, ℝ)) =>
          z 1 ⟨min u T, min_le_right u T⟩ -
            z 0 ⟨min u T, min_le_right u T⟩)
        {0} T w isClosed_singleton ((hc 1).sub (hc 0)) hlt
      have hmin : min (firstMeetingTime T w) T = firstMeetingTime T w :=
        min_eq_left hcap
      change w 1 ⟨min (firstMeetingTime T w) T, _⟩ -
        w 0 ⟨min (firstMeetingTime T w) T, _⟩ = 0 at hhit
      have heq : w 1 ⟨firstMeetingTime T w, hcap⟩ -
          w 0 ⟨firstMeetingTime T w, hcap⟩ = 0 := by
        simpa only [hmin] using hhit
      exact (sub_eq_zero.mp heq).symm)
  else w

end PathLaws

end
