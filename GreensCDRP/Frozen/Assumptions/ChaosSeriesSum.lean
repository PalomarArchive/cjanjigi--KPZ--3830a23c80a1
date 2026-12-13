module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section

namespace GreensCDRP

open MeasureTheory Filter Topology

def HasChaosSeriesSum {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (I : (k : ℕ) → (Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)) →L[ℝ] Lp ℝ 2 P))
    (β : ℝ) (f : (k : ℕ) → (Fin k → ℝ × ℝ) → ℝ) (V : Lp ℝ 2 P) : Prop :=
  ∃ g : (k : ℕ) → Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)),
    (∀ k : ℕ, 1 ≤ k → (g k : (Fin k → ℝ × ℝ) → ℝ) =ᵐ[volume] f k) ∧
    Tendsto (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, β ^ k • I k (g k)) atTop (𝓝 V)

end GreensCDRP

end
