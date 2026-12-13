module

public import Mathlib.Tactic.FunProp
public import GreensCDRP.Frozen.SHE.SheGreen

@[expose] public section


namespace KPZHorizon

noncomputable def sheReflectedGreen (z : GreensCDRP.NormalizedGreenFunction)
    (β : ℝ) : C(↥GreensCDRP.strictTimeOrderedQuadruples, ℝ) :=
  (GreensCDRP.sheGreen z β).comp
    ⟨fun p => ⟨(p.1.1, -p.1.2.1, p.1.2.2.1, -p.1.2.2.2), p.2⟩,
      Continuous.subtype_mk (by fun_prop) _⟩

end KPZHorizon

end
