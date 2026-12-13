module

public import GreensCDRP.Setting.GreenFunction
public import GreensCDRP.Frozen.Assumptions.StrictTimeOrderedQuadruples
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic.FunProp

@[expose] public section


namespace GreensCDRP

noncomputable def sheGreen (z : GreensCDRP.NormalizedGreenFunction) (β : ℝ) :
    C(↥GreensCDRP.strictTimeOrderedQuadruples, ℝ) where
  toFun p := GreensCDRP.greenFunction z β p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2
  continuous_toFun := by
    change Continuous (fun p : ↥GreensCDRP.strictTimeOrderedQuadruples =>
      GreensCDRP.heat (p.1.2.2.1 - p.1.1) (p.1.2.2.2 - p.1.2.1) *
        z (⟨p.1, (show p.1.1 < p.1.2.2.1 from p.2).le⟩, β))
    have hheat : (fun p : ↥GreensCDRP.strictTimeOrderedQuadruples =>
        GreensCDRP.heat (p.1.2.2.1 - p.1.1) (p.1.2.2.2 - p.1.2.1)) =
        (fun p => (Real.sqrt (2 * Real.pi * (p.1.2.2.1 - p.1.1)))⁻¹ *
          Real.exp (-((p.1.2.2.2 - p.1.2.1) ^ 2) /
            (2 * (p.1.2.2.1 - p.1.1)))) := by
      funext p
      rw [GreensCDRP.heat, Set.indicator_of_mem
        (show p.1.2.2.1 - p.1.1 ∈ Set.Ioi 0 from sub_pos.mpr p.2), mul_one]
    change Continuous ((fun p : ↥GreensCDRP.strictTimeOrderedQuadruples => GreensCDRP.heat
      (p.1.2.2.1 - p.1.1) (p.1.2.2.2 - p.1.2.1)) *
        (fun p : ↥GreensCDRP.strictTimeOrderedQuadruples =>
          z (⟨p.1, (show p.1.1 < p.1.2.2.1 from p.2).le⟩, β)))
    rw [hheat]
    refine Continuous.mul (Continuous.mul ?_ ?_) ?_
    · exact Continuous.inv₀ (by fun_prop) (fun p =>
        (Real.sqrt_pos.mpr (mul_pos (mul_pos two_pos Real.pi_pos)
          (sub_pos.mpr p.2))).ne')
    · exact Real.continuous_exp.comp (Continuous.div (by fun_prop) (by fun_prop)
        (fun p => (mul_pos two_pos (sub_pos.mpr p.2)).ne'))
    · exact z.continuous.comp ((Continuous.subtype_mk (by fun_prop) _).prodMk
        continuous_const)

end GreensCDRP

end
