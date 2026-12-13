-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GreensCDRP.Setting.GreenFunction
public import GreensCDRP.Noise.SpaceTimeNoise
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Frozen.Assumptions.NoiseFiltration
public import GreensCDRP.Frozen.Assumptions.StrictTimeOrderedQuadruples
public import GreensCDRP.Frozen.Assumptions.Superposition
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic.FunProp
public import GreensCDRP.Frozen.Assumptions.InitialMeasureEvolution
public import GreensCDRP.Frozen.Assumptions.ICM
public import GreensCDRP.Frozen.Assumptions.CICM
public import GreensCDRP.Frozen.Assumptions.MildSolution
public import GreensCDRP.Frozen.MildSolutions.BG.HasContinuousPathOn
public import GreensCDRP.Frozen.MildSolutions.BG.IsIndistinguishableOn
public import HermiteSobolev.Frozen.Gaussian.CanonicalMeasure
public import HermiteSobolev.Frozen.Gaussian.IsWhiteNoise
public import HermiteSobolev.Frozen.ProbabilitySpace.CompletedMeasure
public import GreensCDRP.Frozen.SHE.SheGreen
public import KPZErgodicity.Frozen.Main.Green.GreenSlab
public import KPZErgodicity.Main.Evolution.MildIdentification

@[expose] public section

namespace KPZErgodicity

open MeasureTheory
open scoped ENNReal

theorem exists_green_physical_solution
    (ι : HermiteSobolev.Inclusion) (μ : HermiteSobolev.CanonicalMeasure ι)
    (W : HermiteSobolev.L2 → HermiteSobolev.HDual → ℝ)
    (hW : HermiteSobolev.IsWhiteNoise μ.val W) :
    letI : MeasurableSpace HermiteSobolev.HDual := HermiteSobolev.completedSigma μ.val
    let P := HermiteSobolev.completedMeasure μ.val
    ∃ Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual,
      GreensCDRP.IsNormalizedGreenField P W Z ∧
      (∀ ω, Continuous (GreensCDRP.sheGreen (Z ω) 1)) ∧
      (∀ (s t : ℝ) (hst : s < t),
        Measurable[GreensCDRP.noiseFiltration P W s t hst.le]
          (fun ω => greenSlab (Z ω) s t hst)) ∧
      ∀ f : Measure ℝ, f ∈ GreensCDRP.icm → ∀ s : ℝ,
        (∀ (t : ℝ), s < t → ∀ y : ℝ,
          Integrable (fun x => GreensCDRP.heat (t - s) (y - x)) f) ∧
        ∃ U : ℝ → ℝ → HermiteSobolev.HDual → ℝ,
          GreensCDRP.IsMildSolution P W s (GreensCDRP.noiseFiltration P W s) 1
            (fun t y _ => ∫ x, GreensCDRP.heat (t - s) (y - x) ∂f) U ∧
          (∀ᵐ ω ∂P, GreensCDRP.HasContinuousPathOn (Set.Ioi s) U ω) ∧
          (∀ᵐ ω ∂P, ∀ (t : ℝ) (hst : s < t) (y : ℝ),
            Integrable (fun x => GreensCDRP.sheGreen (Z ω) 1 ⟨(s, x, t, y), hst⟩) f ∧
            0 < GreensCDRP.superposition (Z ω) 1 s t y hst f ∧
            GreensCDRP.superposition (Z ω) 1 s t y hst f < ⊤ ∧
            U t y ω = ∫ x, GreensCDRP.sheGreen (Z ω) 1 ⟨(s, x, t, y), hst⟩ ∂f ∧
            ENNReal.ofReal (U t y ω) =
              GreensCDRP.superposition (Z ω) 1 s t y hst f) ∧
          ∀ V : ℝ → ℝ → HermiteSobolev.HDual → ℝ,
            GreensCDRP.IsMildSolution P W s (GreensCDRP.noiseFiltration P W s) 1
              (fun t y _ => ∫ x, GreensCDRP.heat (t - s) (y - x) ∂f) V →
            (∀ᵐ ω ∂P, GreensCDRP.HasContinuousPathOn (Set.Ioi s) V ω) →
            GreensCDRP.IsIndistinguishableOn P (Set.Ioi s) U V :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZErgodicity.exists_green_physical_solution_provider ι μ W hW
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZErgodicity

end
-- FROZEN_ANCHOR_SUFFIX_END
