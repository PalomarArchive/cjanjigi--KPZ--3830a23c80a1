-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZErgodicity.Frozen.AppendixD.Cemetery
public import KPZErgodicity.Frozen.AppendixD.RadonQuotientTopology
public import KPZErgodicity.Frozen.AppendixC.Extension.Normalize
public import KPZErgodicity.Frozen.AppendixC.Extension.Density
public import KPZErgodicity.Frozen.AppendixC.Extension.IsErgodicInitial
public import GreensCDRP.Frozen.Assumptions.InitialMeasureEvolution
public import KPZInvariance.Frozen.BI.K1Setting.InitialProfile
public import PathLaws.Frozen.BI.P2TwoSided.IsTwoSidedBrownianReal
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.MeasureTheory.Measure.Comap
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import RandomDynamicalSystems
public import GreensCDRP.Frozen.SHE.SheGreen
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Frozen.Assumptions.NoiseSigma
public import KPZErgodicity.Frozen.AppendixC.Green
public import HermiteSobolev.Frozen.Gaussian.CanonicalMeasure
public import HermiteSobolev.Frozen.ProbabilitySpace.CompletedSigma
public import HermiteSobolev.Frozen.ProbabilitySpace.CompletedMeasure
public import KPZErgodicity.Frozen.AppendixD.RadonQuotient
public import KPZErgodicity.Frozen.AppendixC.Extension.State
public import KPZErgodicity.Frozen.AppendixC.Extension.SHEModel
public import KPZErgodicity.Frozen.AppendixC.Extension.IsInvariantInitial
public import KPZErgodicity.Frozen.AppendixC.Extension.StateShift
public import KPZErgodicity.Frozen.AppendixC.Extension.ForwardStateLaw
public import KPZErgodicity.Frozen.Main.StateSpaces.ContinuousStateClass
public import KPZErgodicity.Frozen.Main.MarkovEvolution.IsQuotientEvolution
public import KPZErgodicity.Frozen.Main.MarkovEvolution.QuotientEvolution
public import KPZErgodicity.Frozen.Main.MarkovEvolution.QuotientPathLaw
public import KPZErgodicity.Frozen.Main.StationaryScalar.BrownianProfileDomain
public import KPZErgodicity.Frozen.Main.StationaryScalar.BrownianStateLaw
public import KPZErgodicity.Frozen.Main.StationaryScalar.BrownianClassLaw
public import KPZErgodicity.Frozen.Main.StateSpaces.InstTopologicalSpaceRadonQuotient
public import KPZErgodicity.Frozen.Main.StateSpaces.InstMeasurableSpaceRadonQuotient
public import KPZErgodicity.Frozen.Main.StateSpaces.InstBorelSpaceRadonQuotient
public import KPZErgodicity.Main.Provider.StationaryScalar.BrownianScalarStationaryTotallyErgodic

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter
open scoped Topology ENNReal NNReal

theorem brownian_scalar_stationary_totally_ergodic
    {Ω : Type*} [MeasurableSpace Ω] (M : AppendixCExtension.SHEModel Ω)
    (Q : Measure C(ℝ, ℝ)) [IsProbabilityMeasure Q]
    (hQ : PathLaws.IsTwoSidedBrownianReal (fun b : C(ℝ, ℝ) => b) Q) (lam : ℝ) :
    MeasurableSet (brownianProfileDomain lam) ∧ Q (brownianProfileDomain lam) = 1 ∧
    IsProbabilityMeasure (brownianStateLaw Q lam) ∧
    AppendixCExtension.is_invariant_initial M (brownianStateLaw Q lam) ∧
    ∃ S : QuotientEvolution Ω,
      (∀ ω st q q', is_quotient_evolution (M.green ω) st q q' ↔ S ω st q = q') ∧
      (∀ st, Measurable (fun p : Ω × AppendixD.RadonQuotient => S p.1 st p.2)) ∧
    ∃ R : Measure (ℝ → AppendixCExtension.State), IsProbabilityMeasure R ∧
      Measure.map (fun p => p 0) R = brownianStateLaw Q lam ∧
      Measure.map (fun p : ℝ → AppendixCExtension.State =>
        fun t : Set.Ici (0 : ℝ) => p t) R =
          AppendixCExtension.forwardStateLaw M (brownianStateLaw Q lam) ∧
      Measure.map (fun p : ℝ → AppendixCExtension.State =>
        fun t : ℝ≥0 => continuousStateClass (p t)) R =
          quotientPathLaw M.probability (brownianClassLaw Q lam) S ∧
      (∀ u : ℝ, MeasurePreserving (AppendixCExtension.stateShift u) R R) ∧
      ∀ u : ℝ, u ≠ 0 → Ergodic (AppendixCExtension.stateShift u) R :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZErgodicity.brownian_scalar_stationary_totally_ergodic_provider M Q hQ lam
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZErgodicity

end
-- FROZEN_ANCHOR_SUFFIX_END
