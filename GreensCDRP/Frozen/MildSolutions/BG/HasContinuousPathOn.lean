module

public import Mathlib.Topology.ContinuousOn
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

namespace GreensCDRP

universe u

def HasContinuousPathOn {Ω : Type u} (I : Set ℝ) (U : ℝ → ℝ → Ω → ℝ) (ω : Ω) : Prop :=
  ContinuousOn (fun p : ℝ × ℝ => U p.1 p.2 ω) (I ×ˢ Set.univ)

end GreensCDRP

end
