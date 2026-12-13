module

public import GreensCDRP.Frozen.Assumptions.StrictTimeOrderedQuadruples

@[expose] public section

namespace GreensCDRP

def timeSpaceGapBox (T K δ : ℝ) : Set (ℝ × ℝ × ℝ × ℝ) :=
  {p | p ∈ strictTimeOrderedQuadruples ∧ p.1 ∈ Set.Icc (-T) T ∧
    p.2.2.1 ∈ Set.Icc (-T) T ∧ p.2.1 ∈ Set.Icc (-K) K ∧
    p.2.2.2 ∈ Set.Icc (-K) K ∧ δ ≤ p.2.2.1 - p.1}

end GreensCDRP

end
