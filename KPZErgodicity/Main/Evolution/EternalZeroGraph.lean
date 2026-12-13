module

public import KPZErgodicity.Frozen.Main.EternalSolution.EternalSolution
public import KPZErgodicity.Frozen.Main.SHECocycle.IsSheCocycle
public import KPZErgodicity.Frozen.Main.SHECocycle.IsSheInvariantGraph
public import KPZErgodicity.State.NormalizedProfiles

@[expose] public section

namespace KPZErgodicity

open MeasureTheory
open scoped ENNReal NNReal

/-- `lm:u-f`: normalizing an eternal solution at time zero gives an invariant
graph for the given physical SHE cocycle, separately almost surely at each
positive elapsed time. -/
theorem is_she_invariant_graph_normalize_eternal_zero
    {Ω : Type*} [MeasurableSpace Ω]
    (M : AppendixCExtension.SHEModel Ω) (B : AppendixE.WhiteNoiseBase M.probability)
    (D : SHECocycle B) (hD : is_she_cocycle M B D) (u : EternalSolution M B) :
    is_she_invariant_graph D
      (fun ω => AppendixCExtension.normalize ((u.1 ω).1 0)) := by
  constructor
  · -- Evaluate the measurable continuous path, then continuously normalize it.
    exact AppendixCExtension.normalized_profile_polish.2.measurable.comp
      ((ContinuousMap.measurable_eval 0).comp (measurable_subtype_coe.comp u.2.1))
  · intro t ht
    -- Covariance is used only for this fixed shift, on its own full-measure event.
    filter_upwards [hD.2.2.2.2, u.2.2.1, u.2.2.2 (t : ℝ)]
      with ω hphysical hpath hcovariance
    have htR : (0 : ℝ) < t := ht
    have hshift :
        AppendixCExtension.normalize ((u.1 (B.theta (t : ℝ) ω)).1 0) =
          AppendixCExtension.normalize ((u.1 ω).1 t) := by
      simpa only [zero_add] using hcovariance 0
    rw [hshift]
    change sheCocyclePhi D t ω (AppendixCExtension.normalize ((u.1 ω).1 0)) = _
    -- The eternal path already has value one at the spatial origin at time zero.
    have hzero : (AppendixCExtension.normalize ((u.1 ω).1 0)).1.1 =
        ((u.1 ω).1 0).1 := by
      funext x
      change ((u.1 ω).1 0).1 x / ((u.1 ω).1 0).1 0 = _
      rw [(u.1 ω).2, div_one]
    obtain ⟨d, hd, hn⟩ :=
      hphysical t ht (AppendixCExtension.normalize ((u.1 ω).1 0))
    -- Both denominator values are the real value of the same superposition.
    rw [hzero] at hd
    have hden := (hpath 0 t htR.le 0).2 htR
    have hd_eq : d = ((u.1 ω).1 t).1 0 :=
      hd.2.2.2.2.2.1.trans hden.2.2.2.2.2.1.symm
    apply Subtype.ext
    apply Subtype.ext
    funext x
    -- The strict-time eternal path identity identifies each numerator as well.
    obtain ⟨n, hnum, hx⟩ := hn x
    rw [hzero] at hnum
    have hvalue := (hpath 0 t htR.le x).2 htR
    have hn_eq : n = ((u.1 ω).1 t).1 x :=
      hnum.2.2.2.2.2.1.trans hvalue.2.2.2.2.2.1.symm
    exact hx.trans (congrArg₂ (fun n d : ℝ => n / d) hn_eq hd_eq)

end KPZErgodicity

end
