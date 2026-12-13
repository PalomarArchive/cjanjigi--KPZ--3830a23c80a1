module

public import GreensCDRP.Frozen.Assumptions.TimeOrderedQuadruples

@[expose] public section

namespace GreensCDRP

def timeSpaceBox (T K : ℝ) : Set (ℝ × ℝ × ℝ × ℝ) :=
  {p | p ∈ timeOrderedQuadruples ∧ p.1 ∈ Set.Icc (-T) T ∧
    p.2.2.1 ∈ Set.Icc (-T) T ∧ p.2.1 ∈ Set.Icc (-K) K ∧
    p.2.2.2 ∈ Set.Icc (-K) K}

end GreensCDRP

end
