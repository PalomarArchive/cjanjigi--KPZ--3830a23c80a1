module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Instances.ENNReal.Lemmas

@[expose] public section

namespace GreensCDRP

open scoped ENNReal NNReal

noncomputable def timeSpaceInverseTemperatureHolderSeminorm (α γ η : ℝ) (Γ : Set ((ℝ × ℝ × ℝ) × ℝ))
    (f : ↥Γ → ℝ) : ℝ≥0∞ :=
  ⨆ (p : ↥Γ) (q : ↥Γ) (_ : p ≠ q),
    ENNReal.ofReal (|f p - f q| /
      (|q.1.1.2.1 - p.1.1.2.1| ^ α + |q.1.1.1 - p.1.1.1| ^ α + |q.1.1.2.2 - p.1.1.2.2| ^ γ +
        |q.1.2 - p.1.2| ^ η))

end GreensCDRP

end
