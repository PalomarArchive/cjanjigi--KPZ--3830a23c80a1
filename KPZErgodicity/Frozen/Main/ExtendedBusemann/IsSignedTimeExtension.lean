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
public import KPZErgodicity.Frozen.Main.ExtendedSpace.ContinuousCocycle
public import KPZErgodicity.Frozen.Main.ExtendedBusemann.SignedRecoveryIntegrand

@[expose] public section

namespace KPZErgodicity

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

def is_signed_time_extension (z : GreensCDRP.NormalizedGreenFunction)
    (b : ContinuousCocycle) (s x t y : ℝ) (hst : s < t) : Prop :=
  let g := signedRecoveryIntegrand z b s x s t y hst
  Integrable g ∧ 0 < ∫ w, g w ∧
  IntegrableOn g (Set.Iic x) ∧ IntegrableOn g (Set.Ioi x) ∧
  0 < (∫ w in Set.Iic x, g w) + ∫ w in Set.Ioi x, g w ∧
  b ((s,x),(t,y)) = Real.log (∫ w, g w) ∧
  b ((s,x),(t,y)) = Real.log ((∫ w in Set.Iic x, g w) + ∫ w in Set.Ioi x, g w)

end KPZErgodicity

end
