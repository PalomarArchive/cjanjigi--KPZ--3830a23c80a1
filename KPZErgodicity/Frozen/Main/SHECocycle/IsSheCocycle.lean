module

public import KPZErgodicity.Frozen.AppendixC.Extension.SHEModel
public import KPZErgodicity.Frozen.Main.SHECocycle.SheCocyclePhi
public import GreensCDRP.Frozen.SHE.SheSolutionValue
public import GreensCDRP.Frozen.Assumptions.NoiseSigma

@[expose] public section

namespace KPZErgodicity

open MeasureTheory
open scoped ENNReal NNReal

def is_she_cocycle {Ω : Type*} [MeasurableSpace Ω]
    (M : AppendixCExtension.SHEModel Ω) (B : AppendixE.WhiteNoiseBase M.probability)
    (D : SHECocycle B) : Prop :=
  D.1.toUniformSpace.toTopologicalSpace =
    (inferInstance : TopologicalSpace AppendixCExtension.State) ∧
  (∀ r ω, B.theta r ω = M.noiseShift r ω) ∧
  (∀ (a b : EReal) (hab : a < b),
    B.slab a b = GreensCDRP.noiseSigma M.probability M.noise a b hab) ∧
  (∀ a b : EReal, ¬ a < b →
    B.slab a b = GreensCDRP.nullSigmaAlgebra M.probability) ∧
  ∀ᵐ ω ∂M.probability, ∀ (t : ℝ≥0) (ht : 0 < t) (f : AppendixCExtension.State),
    ∃ d : ℝ,
      GreensCDRP.she_solution_value (M.green ω) 1 0 t 0 ht f.1.1 d ∧
      ∀ x : ℝ, ∃ n : ℝ,
        GreensCDRP.she_solution_value (M.green ω) 1 0 t x ht f.1.1 n ∧
        (sheCocyclePhi D t ω f).1.1 x = n / d

end KPZErgodicity

end
