module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

@[expose] public section

namespace GreensCDRP

open MeasureTheory
open scoped ENNReal

universe u

def HasExponentiallyBoundedInitialMoments {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) (X₀ : Ω → C(ℝ, ℝ)) : Prop :=
  ∀ p : ℝ, 0 < p → ∃ a : ℝ, 0 < a ∧
    (⨆ r : ℝ, ENNReal.ofReal (Real.exp (-(a * |r|))) * ∫⁻ ω, ‖X₀ ω r‖ₑ ^ p ∂P) < ⊤

end GreensCDRP

end
