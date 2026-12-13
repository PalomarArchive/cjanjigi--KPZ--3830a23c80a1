module

public import GreensCDRP.Setting.GreenFunction
public import GreensCDRP.Noise.SpaceTimeNoise
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Frozen.Assumptions.NoiseFiltration
public import GreensCDRP.Frozen.Assumptions.StrictTimeOrderedQuadruples
public import GreensCDRP.Frozen.Assumptions.Superposition
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic.FunProp
public import GreensCDRP.Frozen.SHE.SheGreen

@[expose] public section

namespace KPZErgodicity

open MeasureTheory

noncomputable def greenSlab (z : GreensCDRP.NormalizedGreenFunction)
    (s t : ℝ) (hst : s < t) : C(ℝ × ℝ, ℝ) :=
  ⟨fun p => GreensCDRP.sheGreen z 1 ⟨(s, p.1, t, p.2), hst⟩,
    (GreensCDRP.sheGreen z 1).continuous.comp
      ((continuous_const.prodMk (continuous_fst.prodMk
        (continuous_const.prodMk continuous_snd))).subtype_mk (fun _ => hst))⟩

end KPZErgodicity

end
