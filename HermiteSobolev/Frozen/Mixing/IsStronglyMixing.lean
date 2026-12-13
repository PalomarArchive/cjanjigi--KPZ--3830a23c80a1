module

public import Mathlib.MeasureTheory.Measure.Map
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Logic.Function.Iterate

@[expose] public section

noncomputable section

namespace HermiteSobolev

open MeasureTheory
open Filter
open scoped Topology

def IsStronglyMixing {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (G : Ω → Ω) : Prop :=
  IsProbabilityMeasure P ∧ MeasurePreserving G P P ∧
    ∀ A B : Set Ω, MeasurableSet A → MeasurableSet B →
      Tendsto (fun n : ℕ => P (A ∩ (G^[n]) ⁻¹' B)) atTop (𝓝 (P A * P B))

end HermiteSobolev

end

end
