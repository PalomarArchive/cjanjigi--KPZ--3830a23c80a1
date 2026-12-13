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
public import KPZErgodicity.Frozen.Main.BrownianStart.IsBrownianStartSolution
public import KPZErgodicity.Frozen.Main.BrownianStart.BrownianStartSample
public import KPZErgodicity.Frozen.Main.BrownianStart.BrownianStartFamily
public import KPZErgodicity.Main.Busemann.BrownianStartProofs

@[expose] public section

namespace KPZErgodicity

open MeasureTheory ProbabilityTheory

theorem exists_measurable_brownian_start_family
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0) :
    ∃ U : BrownianStartFamily Ω,
      Measurable (fun q : (ℝ × ℝ) × BrownianStartSample Ω => U q.1 q.2) ∧
      ∀ S lam : ℝ, ∀ᵐ p ∂P.prod BM,
        is_brownian_start_solution (Z p.1) p.2 lam S (U (S, lam) p) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZErgodicity.exists_measurable_brownian_start_family_provider P W hW Z hZ BM hBM
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZErgodicity

end
-- FROZEN_ANCHOR_SUFFIX_END
