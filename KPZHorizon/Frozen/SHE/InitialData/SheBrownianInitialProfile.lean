module

public import KPZHorizon.Frozen.SemiDiscrete.ExpProfile

@[expose] public section


namespace KPZHorizon

noncomputable def sheBrownianInitialProfile (β : PathLaws.Queues.PositiveTemperature)
    (B : C(ℝ, ℝ)) (lam : ℝ) : C(ℝ, ℝ) :=
  expProfile β ⟨fun x => B x + lam * x,
    B.continuous.add (continuous_const.mul continuous_id)⟩

end KPZHorizon

end
