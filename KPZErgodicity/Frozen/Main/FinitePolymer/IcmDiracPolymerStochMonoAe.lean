-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GreensCDRP.Setting.GreenFunction
public import GreensCDRP.Frozen.SHE.SheGreen
public import GreensCDRP.Frozen.Assumptions.Superposition
public import GreensCDRP.Frozen.Polymer.IsM2MPolymer
public import GreensCDRP.Noise.SpaceTimeNoise
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Frozen.Assumptions.StochLE
public import KPZErgodicity.Frozen.Main.FinitePolymer.IsIcmDiracPolymer
public import KPZErgodicity.Main.Polymer.FiniteBoundaryStochMono

@[expose] public section

namespace KPZErgodicity

open MeasureTheory
open scoped ENNReal

theorem icm_dirac_polymer_stoch_mono_ae
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z) :
    ∀ᵐ ω ∂P, ∀ (r t : ℝ) (hrt : r < t) (f : ↥GreensCDRP.icm)
      (x y : ℝ), x < y → ∀ M N : GreensCDRP.PathLaw r t,
      is_icm_dirac_polymer (Z ω) r t hrt f.1 x M →
      is_icm_dirac_polymer (Z ω) r t hrt f.1 y N →
      GreensCDRP.StochLE M.toMeasure N.toMeasure ∧
      ∀ F : GreensCDRP.Path r t → ℝ, Measurable F →
        (∃ C : ℝ, ∀ X, |F X| ≤ C) →
        (∀ X Y, (∀ u, X u ≤ Y u) → F X ≤ F Y) →
        Integrable F M.toMeasure ∧ Integrable F N.toMeasure ∧
        (∫ X, F X ∂M.toMeasure) ≤ ∫ X, F X ∂N.toMeasure :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZErgodicity.icm_dirac_polymer_stoch_mono_ae_provider P W hW Z hZ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZErgodicity

end
-- FROZEN_ANCHOR_SUFFIX_END
