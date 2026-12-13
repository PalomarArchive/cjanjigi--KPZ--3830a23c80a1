module

public import Mathlib.Tactic.FunProp
public import Mathlib.Topology.ContinuousMap.Algebra
public import GreensCDRP.Frozen.SHE.SheGreen

@[expose] public section


namespace KPZHorizon

noncomputable def sheUnitTemperatureGreen (z : GreensCDRP.NormalizedGreenFunction)
    (β : ℝ) (hβ : 0 < β) : C(↥GreensCDRP.strictTimeOrderedQuadruples, ℝ) :=
  β ^ 2 • (GreensCDRP.sheGreen z 1).comp
    ⟨fun p => ⟨(β ^ 4 * p.1.1, β ^ 2 * p.1.2.1, β ^ 4 * p.1.2.2.1,
      β ^ 2 * p.1.2.2.2), mul_lt_mul_of_pos_left p.2 (pow_pos hβ 4)⟩,
      Continuous.subtype_mk (by fun_prop) _⟩

end KPZHorizon

end
