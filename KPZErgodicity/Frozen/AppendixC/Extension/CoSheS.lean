module

public import KPZErgodicity.Frozen.AppendixC.Extension.US
public import KPZErgodicity.Frozen.AppendixC.Extension.SHEModel

@[expose] public section

namespace KPZErgodicity.AppendixCExtension

open MeasureTheory Filter
open scoped ENNReal Topology

/-- `coShe_S` in `sec:unique`: restrict the existing Green field, at β = 1. -/
noncomputable def coSheS {Ω : Type*} [MeasurableSpace Ω] (M : SHEModel Ω) (S : ℝ) (ω : Ω) : C(US S, ℝ) where
  toFun q := GreensCDRP.greenFunction (M.green ω) 1 q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2.2
  continuous_toFun := by
    have hgap : ∀ q : US S, 0 < q.1.2.2.1 - q.1.1 := fun q => sub_pos.mpr q.2.2
    have hsqrt : ∀ q : US S, Real.sqrt (2 * Real.pi * (q.1.2.2.1 - q.1.1)) ≠ 0 := by
      intro q
      exact (Real.sqrt_pos.2 (mul_pos (mul_pos (by norm_num) Real.pi_pos) (hgap q))).ne'
    have hden : ∀ q : US S, 2 * (q.1.2.2.1 - q.1.1) ≠ 0 := by
      intro q
      exact (mul_pos (by norm_num) (hgap q)).ne'
    have hformula : ∀ q : US S,
        GreensCDRP.greenFunction (M.green ω) 1 q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2.2 =
        (Real.sqrt (2 * Real.pi * (q.1.2.2.1 - q.1.1)))⁻¹ *
          Real.exp (-((q.1.2.2.2 - q.1.2.1) ^ 2) / (2 * (q.1.2.2.1 - q.1.1))) *
          M.green ω (⟨q.1, q.2.2.le⟩, 1) := by
      intro q
      simp [GreensCDRP.greenFunction, GreensCDRP.normalizedGreen, GreensCDRP.heat,
        show q.1.2.2.1 - q.1.1 ∈ Set.Ioi (0 : ℝ) from hgap q]
    simp_rw [hformula]
    fun_prop

end KPZErgodicity.AppendixCExtension

end
