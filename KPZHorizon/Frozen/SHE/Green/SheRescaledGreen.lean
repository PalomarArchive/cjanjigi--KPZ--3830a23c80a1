module

public import Mathlib.Tactic.FunProp
public import Mathlib.Topology.ContinuousMap.Algebra
public import GreensCDRP.Frozen.SHE.SheGreen

@[expose] public section


namespace KPZHorizon

noncomputable def sheRescaledGreen (z : GreensCDRP.NormalizedGreenFunction)
    (β lam : ℝ) (hlam : 0 < lam) : C(↥GreensCDRP.strictTimeOrderedQuadruples, ℝ) :=
  lam • (GreensCDRP.sheGreen z (β / Real.sqrt lam)).comp
    ⟨fun p => ⟨(lam ^ 2 * p.1.1, lam * p.1.2.1, lam ^ 2 * p.1.2.2.1,
      lam * p.1.2.2.2), mul_lt_mul_of_pos_left p.2 (pow_pos hlam 2)⟩,
      Continuous.subtype_mk (by fun_prop) _⟩

end KPZHorizon

end
