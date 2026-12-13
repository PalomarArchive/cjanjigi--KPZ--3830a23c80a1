-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZErgodicity.Frozen.Main.BrownianStart.BrownianStartSample
public import KPZErgodicity.Frozen.Main.BrownianStart.BrownianStartSolution
public import KPZErgodicity.Frozen.Main.BrownianStart.BrownianStartValue
public import KPZErgodicity.Frozen.Main.BrownianStart.IsBrownianStartSolution
public import PathLaws.Frozen.KH.BrownianTools.IsTwoSidedBrownianWithDrift
public import GreensCDRP.Frozen.Assumptions.WhiteNoise
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import KPZErgodicity.Main.Provider.StationaryMean.StationaryBrownianMean

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal

namespace KPZErgodicity

/-- The SHE started independently from pinned variance-one two-sided Brownian
motion has a measurable positive solution with integrable height at zero and
mean minus t/24. Source: `SHE`, `NEind`, `f-la`, `def:bS`; lane B route. -/
theorem stationary_brownian_mean
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0) :
    ∃ U : BrownianStartSample Ω → BrownianStartSolution,
      Measurable U ∧
      (∀ᵐ p ∂P.prod BM, is_brownian_start_solution (Z p.1) p.2 0 0 (U p)) ∧
      ∀ t : Set.Ici (0 : ℝ),
        Integrable (fun p => Real.log (brownianStartValue 0 (U p) t t.2 0)) (P.prod BM) ∧
        (∫ p, Real.log (brownianStartValue 0 (U p) t t.2 0) ∂P.prod BM) = -t.1 / 24 :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZErgodicity.stationary_brownian_mean_provider P W hW Z hZ BM hBM
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZErgodicity

end
-- FROZEN_ANCHOR_SUFFIX_END
