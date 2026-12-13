module

public import KPZErgodicity.Main.Evolution.MeasureFlow
public import KPZErgodicity.Main.Evolution.SHECocycleAux
public import KPZErgodicity.CanonicalNoise.WhiteNoiseBase
public import GreensCDRP.Topology.CICM.Basic
public import KPZErgodicity.Frozen.AppendixC.Extension.SHEModel
public import KPZErgodicity.Frozen.AppendixC.Extension.Normalize
public import KPZErgodicity.Frozen.AppendixE.CocycleIsInvariantGraph
public import KPZErgodicity.Frozen.AppendixE.IsMarkovianGraph
public import GreensCDRP.Frozen.SHE.SheSolutionValue
public import GreensCDRP.Frozen.Assumptions.NoiseSigma
public import Mathlib.Topology.ContinuousMap.Compact
public import KPZErgodicity.Frozen.Main.SHECocycle.SHECocycle
public import KPZErgodicity.Frozen.Main.SHECocycle.SheCocyclePhi
public import KPZErgodicity.Frozen.Main.SHECocycle.IsSheCocycle
public import KPZErgodicity.Frozen.Main.SHECocycle.SheCocycleAeEq
public import KPZErgodicity.Frozen.Main.SHECocycle.IsSheInvariantGraph

public import KPZErgodicity.Main.Provider.SHECocycle.SheCocycleExistsAeUnique
public import KPZErgodicity.Main.Provider.SHECocycle.SheCocycleRegular
public import KPZErgodicity.Main.Provider.SHECocycle.SheCocycleFixedShift

@[expose] public section

/-! # The continuous SHE cocycle

Provider definitions and cocycle consequences. Source pin SHA-256
48e06978df2a1443039e5c79f1173d34ca79ca68ba763907daafe39afadb9426;
labels `phi-def`, `fi-coc`, `fi-inv`, `NEind`, and `CK8`.
KE16 uses the sealed Appendix E base and cocycle: completed measurability is
asserted at fixed times, with joint time/state continuity on a common event.
No joint measurability on the completed time/sample product is asserted.

`AppendixCExtension.State` is the normalized representative of CICP, with its
existing finer topology and Borel sigma field. A compatible metric is carried
as data solely to instantiate the sealed metric-space Cocycle interface.
The characterized cocycle is asserted to exist and be unique modulo one common
null event; no witness is selected from a draft theorem. The standing temporal
action and noise bands are identified with those of the supplied SHEModel.
There are no additional errata or open statement questions.
-/

namespace KPZErgodicity

open MeasureTheory
open scoped ENNReal NNReal

/-! ### `phi-def`: the cocycle carrier and its defining formula -/

example {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (B : AppendixE.WhiteNoiseBase P) : SHECocycle B =
      ((d : MetricSpace AppendixCExtension.State) ×
        @AppendixE.Cocycle Ω AppendixCExtension.State _ d _ P B) := rfl

example {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : AppendixE.WhiteNoiseBase P} (D : SHECocycle B)
    (t : ℝ≥0) (ω : Ω) (f : AppendixCExtension.State) :
    sheCocyclePhi D t ω f =
      @AppendixE.Cocycle.phi Ω AppendixCExtension.State _ D.1 _ P B D.2 t ω f := rfl

example {Ω : Type*} [MeasurableSpace Ω] (M : AppendixCExtension.SHEModel Ω)
    (B : AppendixE.WhiteNoiseBase M.probability) (D : SHECocycle B) :
    is_she_cocycle M B D ↔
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
          (sheCocyclePhi D t ω f).1.1 x = n / d := Iff.rfl

example {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : AppendixE.WhiteNoiseBase P} (D E : SHECocycle B) :
    she_cocycle_ae_eq D E ↔ ∀ᵐ ω ∂P, ∀ (t : ℝ≥0) (f : AppendixCExtension.State),
      @AppendixE.Cocycle.phi Ω AppendixCExtension.State _ D.1 _ P B D.2 t ω f =
        @AppendixE.Cocycle.phi Ω AppendixCExtension.State _ E.1 _ P B E.2 t ω f := Iff.rfl

/-! ### `fi-inv`: invariant random profiles -/

example {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : AppendixE.WhiteNoiseBase P} (D : SHECocycle B)
    (f : Ω → AppendixCExtension.State) : is_she_invariant_graph D f ↔
      Measurable f ∧ ∀ t : ℝ≥0, 0 < t →
        ∀ᵐ ω ∂P, sheCocyclePhi D t ω (f ω) = f (B.theta (t : ℝ) ω) := Iff.rfl

example {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (B : AppendixE.WhiteNoiseBase P) (f : Ω → AppendixCExtension.State) :
    AppendixE.is_markovian_graph B f ↔ Measurable[B.pastField] f := Iff.rfl

end KPZErgodicity

end
