module

public import GreensCDRP.Frozen.SHE.SheGreen
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import KPZErgodicity.Frozen.Main.GreenGrid.GreenPositive
public import KPZErgodicity.Frozen.Main.CGHLocalRegularity.CghGoodEvent
public import KPZErgodicity.Frozen.Main.CGHLocalRegularity.CghLocalOscillation

@[expose] public section

namespace KPZErgodicity

open MeasureTheory
open scoped NNReal

def cghLocalFluctuationEvent {Ω : Type*} (Z : GreensCDRP.NormalizedGreenField Ω)
    (t : Set.Ioi (0 : ℝ)) (ε : Set.Ioc (0 : ℝ) 1) (s : ℝ≥0) (x : ℝ) : Set Ω :=
  {ω | ∃ hz : green_positive (Z ω),
    (s : ℝ) * Real.sqrt (ε : ℝ) ≤ cghLocalOscillation ⟨Z ω, hz⟩ t ε x ∧
      ⟨Z ω, hz⟩ ∈ cghGoodEvent t ε s x}

end KPZErgodicity

end
