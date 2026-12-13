module

public import GreensCDRP.Polymer.PathLaw
public import Mathlib.MeasureTheory.Constructions.Pi

@[expose] public section

namespace GreensCDRP

open MeasureTheory Set
open scoped ENNReal

universe u

noncomputable def kmgIndependentLaw {n : ℕ} {s t : ℝ}
    (Q : Fin n → PathLaw s t) : Measure (Fin n → Path s t) :=
  Measure.pi (fun i => (Q i).toMeasure)

end GreensCDRP

end
