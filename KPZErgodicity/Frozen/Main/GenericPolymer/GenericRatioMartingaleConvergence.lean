-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZErgodicity.Frozen.AppendixC.Extension.US
public import KPZErgodicity.Frozen.AppendixC.Extension.RS
public import KPZErgodicity.Frozen.AppendixC.Extension.GammaS
public import KPZErgodicity.Frozen.AppendixC.Extension.IsExtension
public import KPZErgodicity.Frozen.AppendixC.Extension.IsErgodicInitial
public import GreensCDRP.Frozen.Assumptions.CICM
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Topology.MetricSpace.Holder
public import KPZErgodicity.Frozen.AppendixC.Extension.State
public import KPZErgodicity.Frozen.AppendixC.Extension.Gamma
public import KPZErgodicity.Frozen.AppendixC.Extension.SHEModel
public import KPZErgodicity.Frozen.Main.BackwardPolymer.BackwardPolymerPath
public import KPZErgodicity.Frozen.Main.StationaryExtension.GenericGreen
public import KPZErgodicity.Frozen.Main.GenericPolymer.GenericPolymerFamily
public import KPZErgodicity.Frozen.Main.GenericPolymer.IsGenericPolymerFamily
public import KPZErgodicity.Frozen.Main.GenericPolymer.GenericPolymerPast
public import KPZErgodicity.Frozen.Main.GenericPolymer.GenericRatioTime
public import KPZErgodicity.Frozen.Main.GenericPolymer.GenericRatioMartingale
public import KPZErgodicity.Frozen.Main.GenericPolymer.GenericRatioTimeFilter
public import KPZErgodicity.Main.Provider.GenericPolymer.GenericRatioMartingaleConvergence

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter
open scoped ENNReal Topology NNReal

theorem generic_ratio_martingale_convergence
    {Ω : Type*} [MeasurableSpace Ω] (M : AppendixCExtension.SHEModel Ω)
    (P : Measure AppendixCExtension.State) [IsProbabilityMeasure P]
    (hP : AppendixCExtension.is_ergodic_initial M P)
    (ν : Measure AppendixCExtension.Gamma) (hν : AppendixCExtension.IsExtension M P ν) :
    ∃ E : Set AppendixCExtension.Gamma, MeasurableSet E ∧ ν E = 1 ∧ ∀ γ ∈ E,
      (∀ (r t : ℝ) (hrt : r < t) (z y : ℝ), 0 < genericGreen γ r z t y hrt) ∧
      ∀ Q : GenericPolymerFamily, is_generic_polymer_family γ Q →
        ∀ s x t y : ℝ,
          (∀ r : GenericRatioTime γ s t y,
            Integrable (genericRatioMartingale γ s x t y r) (Q t y).toMeasure) ∧
          (∀ q r : GenericRatioTime γ s t y, q.1 ≤ r.1 →
            (Q t y).toMeasure[genericRatioMartingale γ s x t y r |
              genericPolymerPast t q.1 q.2.2.1.le] =ᵐ[(Q t y).toMeasure]
                genericRatioMartingale γ s x t y q) ∧
          ∃ L : BackwardPolymerPath t → ℝ,
            Integrable L (Q t y).toMeasure ∧
            (∀ᵐ X ∂(Q t y).toMeasure,
              Tendsto (fun r => genericRatioMartingale γ s x t y r X)
                (genericRatioTimeFilter γ s t y) (𝓝 (L X))) ∧
            (∀ r : GenericRatioTime γ s t y,
              Integrable (fun X => |genericRatioMartingale γ s x t y r X - L X|)
                (Q t y).toMeasure) ∧
            Tendsto (fun r => ∫ X, |genericRatioMartingale γ s x t y r X - L X|
              ∂(Q t y).toMeasure) (genericRatioTimeFilter γ s t y) (𝓝 0) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by sorry
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZErgodicity

end
-- FROZEN_ANCHOR_SUFFIX_END
