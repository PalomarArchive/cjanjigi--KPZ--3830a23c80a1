module

public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.DenseEmbedding

/-!
# Run 057 item GD: positivity from a continuous reciprocal on a dense set

If `f` and `g` are continuous, `f` is positive on a dense sequence and `f * g = 1` there, then `f`
is positive everywhere.

Origin: Run 056 (R4, positivity); intake audit F (Run 057), which made the interface a `sorry`
statement and kept the complete proof as the calibration.
-/

public section

namespace GreensCDRP

/-- A continuous reciprocal constructed on a dense set rules out zeros everywhere. -/
theorem positive_of_dense_continuous_reciprocal {X : Type*} [TopologicalSpace X]
    (d : ℕ → X) (hd : DenseRange d) (f g : X → ℝ)
    (hf : Continuous f) (hg : Continuous g)
    (hpos : ∀ n : ℕ, 0 < f (d n)) (hprod : ∀ n : ℕ, f (d n) * g (d n) = 1) :
    ∀ x : X, 0 < f x := by
  have hm : (fun x => f x * g x) = fun _ => (1 : ℝ) :=
    hd.equalizer (hf.mul hg) continuous_const (funext hprod)
  intro x
  have hn : 0 ≤ f x :=
    hd.induction_on x (isClosed_le continuous_const hf) (fun n => (hpos n).le)
  have hne : f x ≠ 0 := by
    intro hz
    have hx := congrFun hm x
    simp only [hz, zero_mul, zero_ne_one] at hx
  exact lt_of_le_of_ne hn hne.symm

end GreensCDRP

end
