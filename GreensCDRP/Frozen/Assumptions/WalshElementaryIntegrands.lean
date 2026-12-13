module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod

@[expose] public section

namespace GreensCDRP

open MeasureTheory
open scoped ENNReal

def walshElementaryIntegrands {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (s : ℝ)
    (G : (t : ℝ) → s ≤ t → MeasurableSpace Ω) (q : ℝ≥0∞) :
    Set (Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ)))) :=
  {X | ∃ (a b : ℝ) (has : s ≤ a) (B : Set ℝ) (Y : Ω → ℝ), a < b ∧ MeasurableSet B ∧
    volume B ≠ ∞ ∧ Measurable[G a has] Y ∧ MemLp Y q P ∧
    (X : Ω × (ℝ × ℝ) → ℝ) =ᵐ[P.prod (volume : Measure (ℝ × ℝ))]
      fun p => Y p.1 * (Set.Ioc a b ×ˢ B).indicator (fun _ => (1 : ℝ)) p.2}

end GreensCDRP

end
