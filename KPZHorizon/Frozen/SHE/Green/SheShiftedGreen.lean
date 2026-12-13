module

public import Mathlib.Tactic.FunProp
public import GreensCDRP.Frozen.SHE.SheGreen

@[expose] public section


namespace KPZHorizon

noncomputable def sheShiftedGreen (z : GreensCDRP.NormalizedGreenFunction)
    (β u a : ℝ) : C(↥GreensCDRP.strictTimeOrderedQuadruples, ℝ) :=
  (GreensCDRP.sheGreen z β).comp
    ⟨fun p => ⟨(p.1.1 + u, p.1.2.1 + a, p.1.2.2.1 + u, p.1.2.2.2 + a),
      add_lt_add_of_lt_of_le (show p.1.1 < p.1.2.2.1 from p.2) (le_refl u)⟩, Continuous.subtype_mk (by fun_prop) _⟩

end KPZHorizon

end
