module

public import PathLaws.Frozen.KH.Queues.PositiveTemperature
public import PathLaws.Frozen.KH.Queues.PinnedPath
public import KPZHorizon.Frozen.StateSpace.YSpaceReal
public import KPZHorizon.Frozen.StateSpace.XSpaceReal
public import KPZHorizon.Frozen.StateSpace.IsScriptD
public import KPZHorizon.Frozen.FiniteLaw.OrderedDrifts
public import KPZHorizon.Frozen.FiniteLaw.IsNu
public import PathLaws.Frozen.KH.Queues.PinnedPathCoeFun

@[expose] public section

open MeasureTheory PathLaws.Queues

namespace KPZHorizon

def is_mu (β : PositiveTemperature) {n : ℕ} (lam : OrderedDrifts n)
    (μ : Measure (Fin n → PinnedPath)) : Prop :=
  ∃ ν : Measure (ySpaceReal n), is_nu lam (Measure.map Subtype.val ν) ∧
    ∃ F : ySpaceReal n → xSpaceReal n,
      (∀ Y, is_script_d β Y.1 (F Y).1) ∧ Measurable F ∧
        μ = Measure.map (fun Y => (F Y).1) ν

end KPZHorizon

end
