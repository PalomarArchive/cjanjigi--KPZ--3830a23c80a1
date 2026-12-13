module

public import KPZErgodicity.Frozen.AppendixC.Extension.InstBorelSpaceState

@[expose] public section

namespace KPZErgodicity.AppendixCExtension

open MeasureTheory Filter
open scoped ENNReal Topology

/-- `sec:unique`: the representative f/f(0) of a positive density's class. -/
noncomputable def normalize (f : Profile) : State := by
  let g : Profile := ⟨fun x => f.1 x / f.1 0, by
    refine ⟨f.2.1.div_const _, (fun x => div_pos (f.2.2.1 x) (f.2.2.1 0)), ?_⟩
    intro a ha
    simp_rw [div_eq_mul_inv, ← mul_assoc,
      ENNReal.ofReal_mul (mul_nonneg (Real.exp_pos _).le (f.2.2.1 _).le)]
    rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_lt_top (f.2.2.2 a ha) ENNReal.ofReal_lt_top⟩
  exact ⟨g, div_self (f.2.2.1 0).ne'⟩

end KPZErgodicity.AppendixCExtension

end
