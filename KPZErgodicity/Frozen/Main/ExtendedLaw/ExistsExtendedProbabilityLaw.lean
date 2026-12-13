-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GreensCDRP.Setting.GreenFunction
public import GreensCDRP.Noise.SpaceTimeNoise
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Frozen.Assumptions.StrictTimeOrderedQuadruples
public import GreensCDRP.Frozen.Assumptions.Superposition
public import PathLaws.Frozen.KH.BrownianTools.IsTwoSidedBrownianWithDrift
public import KPZInvariance.Frozen.BI.K1Setting.InitialProfile
public import KPZInvariance.Frozen.BI.K18MainTheorem.DriftReanchor
public import HermiteSobolev.Frozen.Gaussian.CanonicalMeasure
public import HermiteSobolev.Frozen.Symmetry.DualSymmetry
public import Mathlib.MeasureTheory.Constructions.Projective
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.FunProp
public import Mathlib.Probability.Kernel.Defs
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import HermiteSobolev.Frozen.ProbabilitySpace.CompletedSigma
public import HermiteSobolev.Frozen.ProbabilitySpace.CompletedMeasure
public import GreensCDRP.Frozen.Assumptions.NoiseSigma
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.IdentDistrib
public import KPZErgodicity.Frozen.Main.BrownianStart.IsBrownianStartSolution
public import KPZErgodicity.Frozen.Main.BrownianStart.FiniteStartIncrements
public import KPZErgodicity.Frozen.Main.BrownianStart.BrownianStartSample
public import KPZErgodicity.Frozen.Main.BrownianStart.BrownianStartFamily
public import KPZErgodicity.Frozen.Main.BrownianRestart.BrownianFutureGreen
public import KPZErgodicity.Frozen.Main.BrownianRestart.FiniteStartLawReadout
public import KPZErgodicity.Frozen.Main.BrownianRestart.FiniteStartLaw
public import KPZErgodicity.Frozen.Main.ExtendedSpace.DenseSlopeIndex
public import KPZErgodicity.Frozen.Main.ExtendedSpace.ExtendedSpace
public import KPZErgodicity.Frozen.Main.ExtendedSpace.ExtendedBase
public import KPZErgodicity.Frozen.Main.CesaroLaw.FiniteStartCesaroLaw
public import KPZErgodicity.Frozen.Main.CesaroLaw.CesaroWeakConvergence
public import KPZErgodicity.Frozen.Main.ExtendedLaw.ExtendedSigma
public import KPZErgodicity.Frozen.Main.ExtendedLaw.ExtendedProbability
public import KPZErgodicity.Frozen.Main.ExtendedLaw.ExtendedFutureNoise
public import KPZErgodicity.Frozen.Main.ExtendedLaw.ExtendedPastCocycles
public import KPZErgodicity.Frozen.Main.ExtendedLaw.ExtendedTranslation
public import KPZErgodicity.Frozen.Main.ExtendedLaw.ExtendedFuturePair
public import KPZErgodicity.Frozen.Main.ExtendedLaw.FuturePairSpatialTranslation
public import KPZErgodicity.Frozen.Main.ExtendedLaw.IsSpatiallyErgodicFuturePair
public import KPZErgodicity.Main.Provider.ExtendedLaw.ExistsExtendedProbabilityLaw

@[expose] public section

namespace KPZErgodicity

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

theorem exists_extended_probability_law
    (ι : HermiteSobolev.Inclusion) (V : HermiteSobolev.L2Actions)
    (R : HermiteSobolev.TestActions ι V) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (D : Set ℝ) [Countable D] (hdense : Dense D) :
    ∃ (U : BrownianStartFamily HermiteSobolev.HDual)
      (hreadout : ∀ (T : ℝ) (Q : Set.Iic T),
        AEMeasurable (finiteStartLawReadout D T U Q) (P.1.prod BM))
      (hkernel : ∀ T : ℝ,
        Measurable (fun Q => finiteStartLaw P.1 BM D T U Q (hreadout T Q))),
      (∀ S lam : ℝ, ∀ᵐ p ∂P.1.prod BM,
        is_brownian_start_solution (Z p.1) p.2 lam S (U (S, lam) p)) ∧
      ∃ (ν : Measure (ExtendedSpace HermiteSobolev.HDual D)) (S : ℕ → ℝ),
        IsProbabilityMeasure ν ∧ Tendsto S atTop atBot ∧
        (∀ (T : ℝ) (Q : Set.Iio T),
          IsProbabilityMeasure (finiteStartCesaroLaw P.1 BM D T U
            (hreadout T) (hkernel T) Q)) ∧
        (∀ T : ℝ, cesaro_weak_convergence P.1 BM D T U
          (hreadout T) (hkernel T) ν S) ∧
        ν.map extendedBase = P.1 ∧
        @MeasurePreserving (ExtendedSpace HermiteSobolev.HDual D) HermiteSobolev.HDual
          (extendedSigma ν) (HermiteSobolev.completedSigma P.1) extendedBase
          (extendedProbability ν) (HermiteSobolev.completedMeasure P.1) ∧
        (∀ r z : ℝ,
          @MeasurePreserving (ExtendedSpace HermiteSobolev.HDual D)
            (ExtendedSpace HermiteSobolev.HDual D) (extendedSigma ν) (extendedSigma ν)
            (extendedTranslation R D r z) (extendedProbability ν) (extendedProbability ν)) ∧
        (∀ T : ℝ, Indep (extendedPastCocycles HermiteSobolev.HDual D T)
          (extendedFutureNoise ν W T) (extendedProbability ν)) ∧
        (∀ (T S : ℝ) (hST : S ≤ T) (lam : DenseSlopeIndex D),
          IdentDistrib (extendedFuturePair Z T lam)
            (fun p : BrownianStartSample HermiteSobolev.HDual =>
              (brownianFutureGreen (Z p.1) T,
                finiteStartIncrements S T hST (U (S, lam) p))) ν (P.1.prod BM)) ∧
        (∀ (T : ℝ) (lam : DenseSlopeIndex D) (z : ℝ),
          MeasurePreserving (futurePairSpatialTranslation T z)
            (ν.map (extendedFuturePair Z T lam)) (ν.map (extendedFuturePair Z T lam))) ∧
        ∀ (T : ℝ) (lam : DenseSlopeIndex D),
          is_spatially_ergodic_future_pair T (ν.map (extendedFuturePair Z T lam)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZErgodicity.exists_extended_probability_law_provider ι V R P W hW hrecall Z hZ BM hBM D hdense
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZErgodicity

end
-- FROZEN_ANCHOR_SUFFIX_END
