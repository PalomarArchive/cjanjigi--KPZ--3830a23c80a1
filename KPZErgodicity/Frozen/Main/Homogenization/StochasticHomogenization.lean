-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GreensCDRP.Frozen.SHE.SheGreen
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Noise.SpaceTimeNoise
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.Tactic.FunProp
public import GreensCDRP.Frozen.Assumptions.WhiteNoise
public import KPZErgodicity.Frozen.Main.HeightEvolution.IsHeightEvolution
public import KPZErgodicity.Frozen.Main.Homogenization.HomogenizationPotential
public import KPZErgodicity.Frozen.Main.Homogenization.HomogenizationInitialHeight
public import KPZErgodicity.Frozen.Main.Homogenization.HomogenizationCompactError
public import KPZErgodicity.Main.Provider.Homogenization.StochasticHomogenization

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter
open scoped Topology ENNReal

theorem stochastic_homogenization
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z) :
    ∀ᵐ ω ∂P, ∀ (U : HomogenizationPotential) (t : Set.Ioi (0 : ℝ)),
      ∃ H : Set.Ioi (0 : ℝ) → ℝ → ℝ,
        (∀ ε : Set.Ioi (0 : ℝ),
          is_height_evolution (Z ω) (ε.1⁻¹ * t.1) 0
            (le_of_lt (mul_pos (inv_pos.mpr ε.2) t.2))
            (homogenizationInitialHeight U ε) (H ε)) ∧
        ∀ K : Set ℝ, IsCompact K →
          Tendsto (homogenizationCompactError U t H K)
            (Filter.comap (fun ε : Set.Ioi (0 : ℝ) => ε.1) (𝓝[>] 0)) (𝓝 0) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZErgodicity.stochastic_homogenization_provider P W hW Z hZ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZErgodicity

end
-- FROZEN_ANCHOR_SUFFIX_END
