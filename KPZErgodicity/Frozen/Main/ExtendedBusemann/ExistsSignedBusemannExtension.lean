-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GreensCDRP.Frozen.SHE.SheGreen
public import GreensCDRP.Frozen.SHE.SheInitialData
public import GreensCDRP.Frozen.SHE.SheSolutionValue
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import PathLaws.Frozen.KH.BrownianTools.IsTwoSidedBrownianWithDrift
public import KPZInvariance.Frozen.BI.K1Setting.InitialProfile
public import KPZInvariance.Frozen.BI.K18MainTheorem.DriftReanchor
public import HermiteSobolev.Frozen.Gaussian.CanonicalMeasure
public import HermiteSobolev.Frozen.Symmetry.DualSymmetry
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.FunProp
public import GreensCDRP.Setting.GreenFunction
public import GreensCDRP.Noise.SpaceTimeNoise
public import GreensCDRP.Frozen.Assumptions.NoiseFiltration
public import GreensCDRP.Frozen.Assumptions.StrictTimeOrderedQuadruples
public import GreensCDRP.Frozen.Assumptions.Superposition
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import GreensCDRP.Frozen.Assumptions.InitialMeasureEvolution
public import GreensCDRP.Frozen.Assumptions.ICM
public import GreensCDRP.Frozen.Assumptions.CICM
public import GreensCDRP.Frozen.Assumptions.MildSolution
public import GreensCDRP.Frozen.MildSolutions.BG.HasContinuousPathOn
public import GreensCDRP.Frozen.MildSolutions.BG.IsIndistinguishableOn
public import HermiteSobolev.Frozen.Gaussian.IsWhiteNoise
public import HermiteSobolev.Frozen.ProbabilitySpace.CompletedMeasure
public import HermiteSobolev.Frozen.ProbabilitySpace.CompletedSigma
public import GreensCDRP.Frozen.Assumptions.NoiseSigma
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.IdentDistrib
public import KPZErgodicity.Frozen.Main.BrownianStart.IsBrownianStartSolution
public import KPZErgodicity.Frozen.Main.BrownianStart.FiniteStartIncrements
public import KPZErgodicity.Frozen.Main.BrownianStart.BrownianStartSample
public import KPZErgodicity.Frozen.Main.BrownianStart.BrownianStartFamily
public import KPZErgodicity.Frozen.Main.BrownianRestart.BrownianFutureGreen
public import KPZErgodicity.Frozen.Main.BrownianRestart.BrownianSpatialIncrements
public import KPZErgodicity.Frozen.Main.BrownianRestart.FiniteStartLawReadout
public import KPZErgodicity.Frozen.Main.BrownianRestart.FiniteStartLaw
public import KPZErgodicity.Frozen.Main.ExtendedSpace.DenseSlopeIndex
public import KPZErgodicity.Frozen.Main.ExtendedSpace.ExtendedSpace
public import KPZErgodicity.Frozen.Main.ExtendedSpace.ExtendedBase
public import KPZErgodicity.Frozen.Main.ExtendedSpace.ExtendedBusemann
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
public import KPZErgodicity.Frozen.Main.SignedCocycle.BusemannSign
public import KPZErgodicity.Frozen.Main.SignedCocycle.SignedCocycle
public import KPZErgodicity.Frozen.Main.SignedCocycle.SignedCocycleSigma
public import KPZErgodicity.Frozen.Main.SignedCocycle.EqualSignDomain
public import KPZErgodicity.Frozen.Main.SignedCocycle.DenseSignedLimit
public import KPZErgodicity.Frozen.Main.SignedCocycle.SignedSpatialIncrements
public import KPZErgodicity.Frozen.Main.ExtendedBusemann.SignedRecoveryIntegrand
public import KPZErgodicity.Frozen.Main.ExtendedBusemann.IsSignedTimeExtension
public import KPZErgodicity.Main.Provider.ExtendedBusemann.ExistsSignedBusemannExtension

@[expose] public section

namespace KPZErgodicity

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

theorem exists_signed_busemann_extension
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
    (D : Set ℝ) [Countable D] (hdense : Dense D)
    (ν : Measure (ExtendedSpace HermiteSobolev.HDual D))
    (hconstructed :
    ∃ (U : BrownianStartFamily HermiteSobolev.HDual)
      (hreadout : ∀ (T : ℝ) (Q : Set.Iic T),
        AEMeasurable (finiteStartLawReadout D T U Q) (P.1.prod BM))
      (hkernel : ∀ T : ℝ,
        Measurable (fun Q => finiteStartLaw P.1 BM D T U Q (hreadout T Q))),
      (∀ S lam : ℝ, ∀ᵐ p ∂P.1.prod BM,
        is_brownian_start_solution (Z p.1) p.2 lam S (U (S, lam) p)) ∧
      ∃ (S : ℕ → ℝ),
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
          is_spatially_ergodic_future_pair T (ν.map (extendedFuturePair Z T lam))) :
    ∃ F : ExtendedSpace HermiteSobolev.HDual D → SignedCocycle,
      @Measurable (ExtendedSpace HermiteSobolev.HDual D) SignedCocycle
        (extendedSigma ν) signedCocycleSigma F ∧
      (∀ lam : ℝ, ∀ᵐ p ∂extendedProbability ν, lam ∈ equalSignDomain (F p)) ∧
      (∀ (t lam : ℝ) (sig : BusemannSign),
        @IdentDistrib (ExtendedSpace HermiteSobolev.HDual D) C(ℝ, ℝ) C(ℝ × ℝ, ℝ)
          (extendedSigma ν) inferInstance inferInstance
          (fun p => signedSpatialIncrements (F p) lam sig t)
          (fun B => brownianSpatialIncrements B lam) (extendedProbability ν) BM) ∧
      (∃ A : Set (ExtendedSpace HermiteSobolev.HDual D),
        @MeasurableSet (ExtendedSpace HermiteSobolev.HDual D) (extendedSigma ν) A ∧
        extendedProbability ν A = 1 ∧ ∀ p ∈ A,

        (∀ (lam : ℝ) (sig : BusemannSign) (s x t y : ℝ),
          dense_signed_limit D (extendedBusemann p) lam sig ((s,x),(t,y))
            (F p lam sig ((s,x),(t,y)))) ∧

        (∀ (lam : ℝ) (sig : BusemannSign) (t x : ℝ),
          F p lam sig ((t,x),(t,x)) = 0) ∧
        (∀ (lam : ℝ) (sig : BusemannSign) (t x y : ℝ),
          F p lam sig ((t,x),(t,y)) = -F p lam sig ((t,y),(t,x))) ∧

        (∀ (lam : ℝ) (sig : BusemannSign) (s x t y : ℝ) (hst : s < t),
          is_signed_time_extension (Z p.1) (F p lam sig) s x t y hst) ∧
        (∀ (lam : ℝ) (sig : BusemannSign) (s x t y : ℝ), t < s →
          F p lam sig ((s,x),(t,y)) = -F p lam sig ((t,y),(s,x))) ∧

        (∀ (lam : ℝ) (sig : BusemannSign) (r a s x t y : ℝ)
            (hrs : r < s) (hrt : r < t),
          let gs := signedRecoveryIntegrand (Z p.1) (F p lam sig) r a r s x hrs
          let gt := signedRecoveryIntegrand (Z p.1) (F p lam sig) r a r t y hrt
          Integrable gs ∧ 0 < ∫ w, gs w ∧
          Integrable gt ∧ 0 < ∫ w, gt w ∧
          F p lam sig ((s,x),(t,y)) = Real.log (∫ w, gt w) - Real.log (∫ w, gs w)) ∧

        (∀ t x y mu lam : ℝ, x < y → mu < lam →
          F p mu .minus ((t,x),(t,y)) ≤ F p mu .plus ((t,x),(t,y)) ∧
          F p mu .plus ((t,x),(t,y)) ≤ F p lam .minus ((t,x),(t,y)) ∧
          F p lam .minus ((t,x),(t,y)) ≤ F p lam .plus ((t,x),(t,y)) ∧
          F p mu .plus ((t,y),(t,x)) ≤ F p mu .minus ((t,y),(t,x)) ∧
          F p lam .minus ((t,y),(t,x)) ≤ F p mu .plus ((t,y),(t,x)) ∧
          F p lam .plus ((t,y),(t,x)) ≤ F p lam .minus ((t,y),(t,x))) ∧

        (∀ (lam : ℝ) (sig : BusemannSign) (r s t x y z : ℝ),
          F p lam sig ((r,x),(s,y)) + F p lam sig ((s,y),(t,z)) =
            F p lam sig ((r,x),(t,z))) ∧

        (∀ (s x t y lam : ℝ) (sig : BusemannSign),
          Tendsto (fun mu : ℝ => F p mu sig ((s,x),(t,y))) (𝓝[<] lam)
            (𝓝 (F p lam .minus ((s,x),(t,y)))) ∧
          Tendsto (fun mu : ℝ => F p mu sig ((s,x),(t,y))) (𝓝[>] lam)
            (𝓝 (F p lam .plus ((s,x),(t,y))))) ∧

        ∀ (lam : ℝ) (sig : BusemannSign) (r s x t y : ℝ) (hrt : r < t),
          let g := signedRecoveryIntegrand (Z p.1) (F p lam sig) s x r t y hrt
          Integrable g ∧ 0 < ∫ w, g w ∧
          Real.exp (F p lam sig ((s,x),(t,y))) = ∫ w, g w) ∧

      ∀ lam : DenseSlopeIndex D, ∀ᵐ p ∂extendedProbability ν,
        F p lam.1 .minus = extendedBusemann p lam ∧
        F p lam.1 .plus = extendedBusemann p lam :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZErgodicity.exists_signed_busemann_extension_provider ι V R P W hW hrecall Z hZ BM hBM D hdense ν hconstructed
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZErgodicity

end
-- FROZEN_ANCHOR_SUFFIX_END
