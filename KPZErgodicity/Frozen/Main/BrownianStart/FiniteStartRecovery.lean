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
public import KPZErgodicity.Frozen.Main.BrownianStart.BrownianStartSolution
public import KPZErgodicity.Frozen.Main.BrownianStart.BrownianStartValue
public import KPZErgodicity.Frozen.Main.BrownianStart.IsBrownianStartSolution
public import KPZErgodicity.Frozen.Main.BrownianStart.FiniteStartIncrements
public import KPZErgodicity.Main.Busemann.BrownianStartProofs

@[expose] public section

namespace KPZErgodicity

open MeasureTheory ProbabilityTheory

theorem finite_start_recovery
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (S lam : ℝ) :
    ∀ᵐ p ∂P.prod BM, ∀ u : BrownianStartSolution,
      is_brownian_start_solution (Z p.1) p.2 lam S u →
      ∀ (r s t x y : ℝ) (hSr : S < r) (hrt : r < t) (hSs : S < s),
        let b := finiteStartIncrements S S le_rfl u
        let g := fun z : ℝ => GreensCDRP.greenFunction (Z p.1) 1 r z t y hrt
        Integrable (fun z => g z * brownianStartValue S u r hSr.le z) ∧
        0 < ∫ z : ℝ, g z * brownianStartValue S u r hSr.le z ∧
        b ((⟨s, hSs.le⟩, x), (⟨t, (hSr.trans hrt).le⟩, y)) =
          Real.log ((∫ z : ℝ, g z * brownianStartValue S u r hSr.le z) /
            brownianStartValue S u s hSs.le x) ∧
        Integrable (fun z => g z * Real.exp (b ((⟨s, hSs.le⟩, x),
          (⟨r, hSr.le⟩, z)))) ∧
        0 < ∫ z : ℝ, g z * Real.exp (b ((⟨s, hSs.le⟩, x), (⟨r, hSr.le⟩, z))) ∧
        b ((⟨s, hSs.le⟩, x), (⟨t, (hSr.trans hrt).le⟩, y)) =
          Real.log (∫ z : ℝ, g z * Real.exp
            (b ((⟨s, hSs.le⟩, x), (⟨r, hSr.le⟩, z)))) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZErgodicity.finite_start_recovery_provider P W hW Z hZ BM hBM S lam
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZErgodicity

end
-- FROZEN_ANCHOR_SUFFIX_END
