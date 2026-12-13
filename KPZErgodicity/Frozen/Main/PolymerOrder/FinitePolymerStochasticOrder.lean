-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GreensCDRP.Polymer.PathLaw
public import GreensCDRP.Frozen.SHE.SheGreen
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Frozen.Assumptions.NoiseSigma
public import GreensCDRP.Noise.SpaceTimeNoise
public import KPZErgodicity.Frozen.AppendixC.Green
public import HermiteSobolev.Frozen.Gaussian.CanonicalMeasure
public import HermiteSobolev.Frozen.ProbabilitySpace.CompletedSigma
public import HermiteSobolev.Frozen.ProbabilitySpace.CompletedMeasure
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic.FunProp
public import Mathlib.Topology.MetricSpace.Holder
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.Order.LiminfLimsup
public import GreensCDRP.Frozen.Assumptions.StochLE
public import GreensCDRP.Frozen.Assumptions.ICM
public import GreensCDRP.Frozen.Assumptions.WhiteNoise
public import GreensCDRP.Frozen.Polymer.IsP2PPolymer
public import KPZErgodicity.Frozen.Main.FinitePolymer.IsIcmDiracPolymer
public import KPZErgodicity.Frozen.Main.PolymerOrder.PolymerPathStochLe
public import KPZErgodicity.Main.Provider.PolymerOrder.FinitePolymerStochasticOrder

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter
open scoped Topology ENNReal

theorem finite_polymer_stochastic_order
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z) :
    ∀ᵐ ω ∂P, ∀ (s t : ℝ) (hst : s < t) (u x v y : ℝ), u ≤ x → v ≤ y →
      (∀ Q R : GreensCDRP.PathLaw s t,
        GreensCDRP.IsP2PPolymer (Z ω) 1 s u t v hst Q →
        GreensCDRP.IsP2PPolymer (Z ω) 1 s x t y hst R →
          polymer_path_stoch_le s t Q R) ∧
      ∀ (f : ↥GreensCDRP.icm) (Q R : GreensCDRP.PathLaw s t),
        is_icm_dirac_polymer (Z ω) s t hst f.1 v Q →
        is_icm_dirac_polymer (Z ω) s t hst f.1 y R →
          polymer_path_stoch_le s t Q R :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZErgodicity.finite_polymer_stochastic_order_provider P W hW Z hZ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZErgodicity

end
-- FROZEN_ANCHOR_SUFFIX_END
