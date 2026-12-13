module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Instances.ENNReal.Lemmas

@[expose] public section

namespace GreensCDRP

open scoped ENNReal

noncomputable def endpointInverseTemperatureHolderSeminorm (α γ η : ℝ) (Γ : Set ((ℝ × ℝ × ℝ × ℝ) × ℝ))
    (f : ↥Γ → ℝ) : ℝ≥0∞ :=
  ⨆ (p : ↥Γ) (q : ↥Γ) (_ : p ≠ q),
    ENNReal.ofReal (|f p - f q| /
      (|p.1.1.2.2.1 - q.1.1.2.2.1| ^ α + |p.1.1.1 - q.1.1.1| ^ α +
        |p.1.1.2.2.2 - q.1.1.2.2.2| ^ γ + |p.1.1.2.1 - q.1.1.2.1| ^ γ +
        |p.1.2 - q.1.2| ^ η))

end GreensCDRP

end
