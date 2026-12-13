module

public import GreensCDRP.Frozen.Assumptions.StrictTimeOrderedTriples

@[expose] public section

namespace GreensCDRP

def timeSpaceTripleGapBox (T K δ : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {p | p ∈ strictTimeOrderedTriples ∧ p.1 ∈ Set.Icc (-T) T ∧
    p.2.1 ∈ Set.Icc (-T) T ∧ p.2.2 ∈ Set.Icc (-K) K ∧ δ ≤ p.2.1 - p.1}

end GreensCDRP

end
