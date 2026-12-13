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
public import KPZErgodicity.Frozen.AppendixC.InitialData.StationaryDatum
public import KPZErgodicity.Frozen.AppendixC.PositiveFiniteIntegral
public import KPZErgodicity.Frozen.AppendixC.Extension.IsExtension
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import KPZErgodicity.Frozen.AppendixD.RadonQuotient
public import KPZErgodicity.Frozen.AppendixC.Extension.SHEModel
public import KPZErgodicity.Frozen.Main.StateSpaces.CemeteryClass
public import KPZErgodicity.Frozen.Main.MarkovEvolution.IsQuotientEvolution
public import KPZErgodicity.Frozen.Main.MarkovEvolution.QuotientEvolution
public import KPZErgodicity.Frozen.Main.TupleClassification.IsErgodicTupleInitial
public import KPZErgodicity.Frozen.Main.TupleClassification.HasClassLogSlopes
public import KPZErgodicity.Frozen.Main.StationaryScalar.SingletonClassLaw
public import KPZErgodicity.Frozen.Main.StationaryScalar.BrownianClassLaw
public import KPZErgodicity.Frozen.Main.ScalarClassification.IsClassSpatialShift
public import KPZErgodicity.Frozen.Main.StateSpaces.InstTopologicalSpaceRadonQuotient
public import KPZErgodicity.Frozen.Main.StateSpaces.InstMeasurableSpaceRadonQuotient
public import KPZErgodicity.Frozen.Main.StateSpaces.InstBorelSpaceRadonQuotient
public import KPZErgodicity.Main.Provider.ScalarClassification.ErgodicScalarEqBrownianOfSpatialInvariance

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter
open scoped Topology ENNReal NNReal

theorem ergodic_scalar_eq_brownian_of_spatial_invariance
    {Ω : Type*} [MeasurableSpace Ω] (M : AppendixCExtension.SHEModel Ω)
    (Q : Measure C(ℝ, ℝ)) [IsProbabilityMeasure Q]
    (hQ : PathLaws.IsTwoSidedBrownianReal (fun b : C(ℝ, ℝ) => b) Q) :
    ∃ T : ℝ → AppendixD.RadonQuotient → AppendixD.RadonQuotient,
      (∀ a q q', is_class_spatial_shift a q q' ↔ T a q = q') ∧
      (∀ a, Measurable (T a)) ∧ ∃ S : QuotientEvolution Ω,
      (∀ ω st q q', is_quotient_evolution (M.green ω) st q q' ↔ S ω st q = q') ∧
      (∀ st, Measurable (fun p : Ω × AppendixD.RadonQuotient => S p.1 st p.2)) ∧
      ∀ ν : Measure AppendixD.RadonQuotient, IsProbabilityMeasure ν →
        is_ergodic_tuple_initial M.probability S (singletonClassLaw ν) →
        ν ≠ Measure.dirac cemeteryClass →
        (∃ a : ℝ, a ≠ 0 ∧ MeasurePreserving (T a) ν ν) →
        ∃ lam : ℝ, (∀ᵐ q ∂ν, has_class_log_slopes q lam lam) ∧
          ν = brownianClassLaw Q lam :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by sorry
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZErgodicity

end
-- FROZEN_ANCHOR_SUFFIX_END
