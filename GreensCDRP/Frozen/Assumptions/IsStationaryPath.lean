module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

namespace GreensCDRP

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

def IsStationaryPath {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : Ω → C(ℝ, ℝ)) : Prop :=
  AEMeasurable X P ∧ ∀ z : ℝ,
    P.map (fun ω => (X ω).comp (ContinuousMap.addRight z)) = P.map X

end GreensCDRP

end
