module

public import GreensCDRP.Frozen.Assumptions.Superposition
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity

@[expose] public section

namespace GreensCDRP

open MeasureTheory

noncomputable def initialMeasureEvolution (z : C(↥timeOrderedQuadruples × ℝ, ℝ)) (β : ℝ)
    (μ : Measure ℝ) (st : {q : ℝ × ℝ // q.1 ≤ q.2}) : Measure ℝ :=
  if h : st.1.1 < st.1.2 then
    volume.withDensity (fun x => superposition z β st.1.1 st.1.2 x h μ)
  else μ

end GreensCDRP

end
