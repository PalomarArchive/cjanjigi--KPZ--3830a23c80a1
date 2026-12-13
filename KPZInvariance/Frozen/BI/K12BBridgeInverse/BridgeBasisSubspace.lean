module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod

@[expose] public section

open MeasureTheory

namespace KPZInvariance

noncomputable def bridgeBasisSubspace {ι : Type*} [Encodable ι]
    (b : HilbertBasis ι ℝ (Lp ℝ 2 (volume : Measure (ℝ × ℝ))))
    (m : ℕ) : Submodule ℝ (Lp ℝ 2 (volume : Measure (ℝ × ℝ))) :=
  Submodule.span ℝ (Set.range (fun j : Fin m =>
    match Encodable.decode₂ ι j.1 with
    | none => 0
    | some i => b i))

end KPZInvariance

end
