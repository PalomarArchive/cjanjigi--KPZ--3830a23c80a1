module
public import KPZHorizon.Frozen.OCY.ScalingLimit.ScaledChaosKernel
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Constructions.Pi

@[expose] public section

open MeasureTheory

namespace KPZHorizon

noncomputable def scaledChaosTerm {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (k : ℕ)
    (I : Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)) →L[ℝ] Lp ℝ 2 P)
    (N : ℕ+) (p : ↥GreensCDRP.strictTimeOrderedQuadruples)
    (hK : MemLp (scaledChaosKernel k N p) 2 volume) : Lp ℝ 2 P :=
  I (hK.toLp (scaledChaosKernel k N p))

end KPZHorizon

end
