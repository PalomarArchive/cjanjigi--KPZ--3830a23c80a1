-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GreensCDRP.Setting.GreenFunction
public import GreensCDRP.Noise.SpaceTimeNoise
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Frozen.Assumptions.StrictTimeOrderedQuadruples
public import GreensCDRP.Frozen.Assumptions.Superposition
public import GreensCDRP.Frozen.Assumptions.ICM
public import PathLaws.Frozen.KH.BrownianTools.IsTwoSidedBrownianWithDrift
public import KPZInvariance.Frozen.BI.K1Setting.InitialProfile
public import KPZInvariance.Frozen.BI.K18MainTheorem.DriftReanchor
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.FunProp
public import KPZInvariance.Frozen.BI.K17bSlice.InstBorelSpaceCicmSlice
public import KPZInvariance.Frozen.BI.K18MainTheorem.IsNormalizedSliceSuperpositionProfile
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Kernel.Defs
public import KPZErgodicity.Frozen.Main.BrownianStart.BrownianStartSolution
public import KPZErgodicity.Frozen.Main.BrownianStart.IsBrownianStartSolution
public import KPZErgodicity.Frozen.Main.BrownianStart.FiniteStartIncrements
public import KPZErgodicity.Frozen.Main.BrownianStart.BrownianStartSample
public import KPZErgodicity.Frozen.Main.BrownianRestart.BrownianFutureGreen
public import KPZErgodicity.Main.Busemann.BrownianRestartProofs

@[expose] public section

namespace KPZErgodicity

open MeasureTheory ProbabilityTheory

theorem finite_start_joint_future_law
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (lam S T : ℝ) (hst : S ≤ T)
    (US UT : BrownianStartSample Ω → BrownianStartSolution)
    (hUS : ∀ᵐ p ∂P.prod BM, is_brownian_start_solution (Z p.1) p.2 lam S (US p))
    (hUT : ∀ᵐ p ∂P.prod BM, is_brownian_start_solution (Z p.1) p.2 lam T (UT p)) :
    IdentDistrib
      (fun p => (brownianFutureGreen (Z p.1) T, finiteStartIncrements S T hst (US p)))
      (fun p => (brownianFutureGreen (Z p.1) T, finiteStartIncrements T T le_rfl (UT p)))
      (P.prod BM) (P.prod BM) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZErgodicity.finite_start_joint_future_law_provider P W hW Z hZ BM hBM lam S T hst US UT hUS hUT
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZErgodicity

end
-- FROZEN_ANCHOR_SUFFIX_END
