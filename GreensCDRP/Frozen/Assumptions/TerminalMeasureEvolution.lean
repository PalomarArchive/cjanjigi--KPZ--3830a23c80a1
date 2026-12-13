module

public import GreensCDRP.Frozen.Assumptions.TerminalSuperposition
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity

@[expose] public section

namespace GreensCDRP

open MeasureTheory

noncomputable def terminalMeasureEvolution (z : C(↥timeOrderedQuadruples × ℝ, ℝ)) (β : ℝ)
    (ζ : Measure ℝ) (st : {q : ℝ × ℝ // q.1 ≤ q.2}) : Measure ℝ :=
  if h : st.1.1 < st.1.2 then
    volume.withDensity (fun y => terminalSuperposition z β st.1.1 st.1.2 y h ζ)
  else ζ

end GreensCDRP

end
