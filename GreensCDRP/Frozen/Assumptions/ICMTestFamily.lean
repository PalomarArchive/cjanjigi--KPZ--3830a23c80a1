module

public import Mathlib.Topology.Algebra.Support
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

namespace GreensCDRP

def IsICMTestFamily (φ : ℕ → ℝ → ℝ) : Prop :=
  (∀ j : ℕ, Continuous (φ j) ∧ (∀ x : ℝ, 0 ≤ φ j x) ∧ HasCompactSupport (φ j)) ∧
  ∀ k : ℕ, 1 ≤ k → ∀ f : ℝ → ℝ, Continuous f → (∀ x : ℝ, 0 ≤ f x) →
    tsupport f ⊆ Set.Icc (-(k : ℝ)) (k : ℝ) →
    ∀ ε : ℝ, 0 < ε → ∃ j : ℕ,
      tsupport (φ j) ⊆ Set.Icc (-(k : ℝ)) (k : ℝ) ∧
      ∀ x : ℝ, |φ j x - f x| < ε

end GreensCDRP

end

