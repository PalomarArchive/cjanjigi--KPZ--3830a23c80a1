-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZErgodicity.Frozen.AppendixC.Extension.IsExtension
public import KPZErgodicity.Frozen.AppendixC.Extension.IsErgodicInitial
public import KPZErgodicity.Frozen.AppendixC.InitialData.PositiveReal
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.Topology.Instances.EReal.Lemmas
public import Mathlib.Topology.Order.LiminfLimsup
public import KPZErgodicity.Frozen.AppendixC.Extension.State
public import KPZErgodicity.Frozen.AppendixC.Extension.Gamma
public import KPZErgodicity.Frozen.AppendixC.Extension.SHEModel
public import KPZErgodicity.Frozen.Main.GenericPolymer.GenericPolymerFamily
public import KPZErgodicity.Frozen.Main.GenericPolymer.IsGenericPolymerFamily
public import KPZErgodicity.Frozen.Main.GenericSpeed.IsDeterministicExtendedSlopes
public import KPZErgodicity.Frozen.Main.StationaryPolymerDeviations.GenericDeviationLimsup
public import KPZErgodicity.Main.Provider.StationaryPolymerDeviations.GenericPolymerDeviations

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter
open scoped ENNReal Topology

theorem generic_polymer_deviations
    {Ω : Type*} [MeasurableSpace Ω] (M : AppendixCExtension.SHEModel Ω)
    (P : Measure AppendixCExtension.State) [IsProbabilityMeasure P]
    (hP : AppendixCExtension.is_ergodic_initial M P)
    (ν : Measure AppendixCExtension.Gamma) (hν : AppendixCExtension.IsExtension M P ν) :
    ∃ E : Set AppendixCExtension.Gamma, MeasurableSet E ∧ ν E = 1 ∧ ∀ γ ∈ E,
      ∀ Q : GenericPolymerFamily, is_generic_polymer_family γ Q →
        ∀ lamMinus lamPlus : EReal, is_deterministic_extended_slopes P lamMinus lamPlus →

          (∀ lam : ℝ, 0 < lam → lamPlus = (lam : EReal) →
            lamMinus = ((-lam : ℝ) : EReal) →
              (∀ mu nu : ℝ, -lam < mu → mu < nu → nu < lam →
                genericDeviationLimsup Q mu nu < 0) ∧
              (∀ nuPrime nu muPrime mu : ℝ, lam < nu → nu < nuPrime →
                muPrime < mu → mu < -lam →
                  genericDeviationLimsup Q muPrime mu < 0 ∧
                  genericDeviationLimsup Q nu nuPrime < 0)) ∧

          ((lamPlus = ⊤ → ∀ a : ℝ, lamMinus = (a : EReal) →
              ∀ mu : ℝ, mu < 0 → genericDeviationLimsup Q mu 0 < 0) ∧
            (lamMinus = ⊥ → ∀ a : ℝ, lamPlus = (a : EReal) →
              ∀ nu : ℝ, 0 < nu → genericDeviationLimsup Q 0 nu < 0)) ∧

          ((lamPlus = ⊤ → ∀ nu : ℝ, 0 < nu → genericDeviationLimsup Q 0 nu = ⊥) ∧
            (lamMinus = ⊥ → ∀ mu : ℝ, mu < 0 →
              genericDeviationLimsup Q mu 0 = ⊥)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by sorry
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZErgodicity

end
-- FROZEN_ANCHOR_SUFFIX_END
