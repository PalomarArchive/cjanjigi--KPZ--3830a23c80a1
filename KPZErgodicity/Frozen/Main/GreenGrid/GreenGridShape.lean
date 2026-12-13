-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GreensCDRP.Setting.GreenFunction
public import GreensCDRP.Frozen.Assumptions.StrictTimeOrderedQuadruples
public import GreensCDRP.Frozen.Assumptions.TimeSpaceTripleGapBox
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Data.PNat.Basic
public import Mathlib.Topology.DiscreteSubset
public import GreensCDRP.Noise.SpaceTimeNoise
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import KPZErgodicity.Frozen.Main.GreenGrid.GreenPositive
public import KPZErgodicity.Frozen.Main.GreenGrid.GreenGridNoAccumulation
public import KPZErgodicity.Frozen.Main.GreenGrid.GreenGridPolynomialCount
public import KPZErgodicity.Frozen.Main.GreenGrid.GreenTerminalGridError
public import KPZErgodicity.Frozen.Main.GreenGrid.GreenSourceGridError
public import KPZErgodicity.Main.Provider.GreenGrid.GreenGridShape

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter
open scoped Topology ENNReal

theorem green_grid_shape
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω) (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (S T V : ℕ+ → Set ℝ)
    (hS : ∀ n : ℕ+, green_grid_no_accumulation (S n))
    (hT : ∀ n : ℕ+, green_grid_no_accumulation (T n))
    (hV : ∀ n : ℕ+, green_grid_no_accumulation (V n))
    (C δ : ℝ) (hC : 0 < C) (hδ : 0 < δ)
    (hcount : green_grid_polynomial_count S T V C δ) :
    ∀ᵐ ω ∂P, ∃ hz : green_positive (Z ω), ∀ M : ℝ, 0 < M →
      Tendsto (greenTerminalGridError ⟨Z ω, hz⟩ S T V C M δ) atTop (𝓝 0) ∧
      Tendsto (greenSourceGridError ⟨Z ω, hz⟩ S T V C M δ) atTop (𝓝 0) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZErgodicity.green_grid_shape_provider P W hW Z hZ S T V hS hT hV C δ hC hδ hcount
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZErgodicity

end
-- FROZEN_ANCHOR_SUFFIX_END
