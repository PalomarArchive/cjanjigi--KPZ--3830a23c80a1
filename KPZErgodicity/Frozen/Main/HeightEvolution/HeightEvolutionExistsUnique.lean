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
public import GreensCDRP.Frozen.Assumptions.CKPZ
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import GreensCDRP.Frozen.SHE.SheInitialData
public import KPZErgodicity.Frozen.Main.HeightEvolution.BorelHeight
public import KPZErgodicity.Frozen.Main.HeightEvolution.IsHeightEvolution
public import KPZErgodicity.Main.Evolution.HeightConjugacy

@[expose] public section

namespace KPZErgodicity

open MeasureTheory
open scoped ENNReal

theorem height_evolution_existsUnique
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z) :
    ∀ᵐ ω ∂P, ∀ f : BorelHeight,
      GreensCDRP.she_initial_data (fun x => Real.exp (f.val x)) →
      ∀ (s t : ℝ) (hst : s ≤ t),
        (∃! g : ℝ → ℝ, is_height_evolution (Z ω) t s hst f g) ∧
        (s < t → ∀ g : ℝ → ℝ, is_height_evolution (Z ω) t s hst f g →
          g ∈ GreensCDRP.ckpz) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZErgodicity.height_evolution_existsUnique_provider P W hW Z hZ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZErgodicity

end
-- FROZEN_ANCHOR_SUFFIX_END
