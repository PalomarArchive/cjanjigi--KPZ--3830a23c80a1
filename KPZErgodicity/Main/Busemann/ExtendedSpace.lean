module

public import KPZErgodicity.Frozen.Main.ExtendedSpace.DenseSlopeIndex
public import KPZErgodicity.Frozen.Main.ExtendedSpace.ContinuousCocycle
public import KPZErgodicity.Frozen.Main.ExtendedSpace.ExtendedSpace
public import KPZErgodicity.Frozen.Main.ExtendedSpace.ExtendedBase
public import KPZErgodicity.Frozen.Main.ExtendedSpace.ExtendedBusemann
public import KPZErgodicity.Frozen.Main.ExtendedSpace.ExtendedFutureRestriction
public import KPZErgodicity.Frozen.Main.ExtendedSpace.CofinalFutureCut
public import KPZErgodicity.Frozen.Main.ExtendedSpace.CofinalFutureRestriction

public import KPZErgodicity.Main.Busemann.BrownianRestart

@[expose] public section

/-! # Extended dense-slope sample space

Dense-slope coordinates and future restrictions for `Omhat2`, `lm:tight`,
and `eq:weaklim`. The Borel product is defined before selection of a law.
-/

open MeasureTheory ProbabilityTheory

namespace KPZErgodicity

/-! ### Dense-slope coordinates and future restrictions -/


example (D : Set ℝ) : DenseSlopeIndex D = ↥D := rfl


example : ContinuousCocycle = C((ℝ × ℝ) × (ℝ × ℝ), ℝ) := rfl


example (Ω : Type*) (D : Set ℝ) : ExtendedSpace Ω D =
    (Ω × (D → C((ℝ × ℝ) × (ℝ × ℝ), ℝ))) := rfl


example {Ω : Type*} {D : Set ℝ} (p : ExtendedSpace Ω D) :
    extendedBase p = p.1 := rfl


example {Ω : Type*} {D : Set ℝ} (p : ExtendedSpace Ω D)
    (lam : DenseSlopeIndex D) (s x t y : ℝ) :
    extendedBusemann p lam ((s,x),(t,y)) = p.2 lam ((s,x),(t,y)) := rfl


example {Ω : Type*} (D : Set ℝ) (T : ℝ) (p : ExtendedSpace Ω D)
    (lam : D) (q : BrownianFuturePoint T × BrownianFuturePoint T) :
    (extendedFutureRestriction D T p).2 lam q =
      p.2 lam ((q.1.1.1,q.1.2),(q.2.1.1,q.2.2)) := rfl


example (n : ℕ) : cofinalFutureCut n = -(n : ℝ) := rfl


example {Ω : Type*} (D : Set ℝ) (m n : ℕ) (hmn : m ≤ n)
    (p : FiniteStartLawSpace Ω D (cofinalFutureCut n)) :
    cofinalFutureRestriction D m n hmn p =
      (p.1, fun lam => finiteStartFutureRestriction (-(n : ℝ)) (-(m : ℝ))
        (neg_le_neg (Nat.cast_le.mpr hmn)) (p.2 lam)) := rfl

end KPZErgodicity

end
