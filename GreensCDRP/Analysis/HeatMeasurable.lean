module

public import GreensCDRP.Frozen.Assumptions.HeatKernel
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-!
# HK: the heat kernel is measurable

Interface of helper item HK (Run 044, audit C note 4). The frozen heat kernel
`ρ(t, x) = (2πt)^{-1/2} e^{-x²/(2t)} 1_{(0,∞)}(t)` is Borel measurable as a function of
`(t, x) ∈ ℝ × ℝ`. Every composition `y ↦ ρ(f y, g y)` with measurable `f`, `g` follows by
`measurable_heat.comp (hf.prodMk hg)`, over any σ-algebra on the domain of `f` and `g`.
-/

public section

namespace GreensCDRP

/-- HK. The heat kernel `(t, x) ↦ ρ(t, x)` is measurable on `ℝ × ℝ`. -/
theorem measurable_heat : Measurable (fun p : ℝ × ℝ => heat p.1 p.2) := by
  unfold heat
  exact (((measurable_const.mul measurable_fst).sqrt.inv).mul
    ((measurable_snd.pow_const 2).neg.div (measurable_const.mul measurable_fst)).exp).mul
    ((measurable_const.indicator measurableSet_Ioi).comp measurable_fst)

end GreensCDRP

end
