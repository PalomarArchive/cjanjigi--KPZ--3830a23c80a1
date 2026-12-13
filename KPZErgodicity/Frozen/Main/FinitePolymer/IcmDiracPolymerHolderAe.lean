-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GreensCDRP.Setting.GreenFunction
public import GreensCDRP.Frozen.SHE.SheGreen
public import GreensCDRP.Frozen.Assumptions.Superposition
public import GreensCDRP.Frozen.Polymer.IsM2MPolymer
public import GreensCDRP.Noise.SpaceTimeNoise
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import KPZErgodicity.Frozen.Main.FinitePolymer.IsIcmDiracPolymer
public import KPZErgodicity.Main.Polymer.FiniteBoundaryProofsAux

@[expose] public section

namespace KPZErgodicity

open MeasureTheory
open scoped ENNReal

theorem icm_dirac_polymer_holder_ae
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z) :
    ∀ᵐ ω ∂P, ∀ (r t : ℝ) (hrt : r < t) (f : ↥GreensCDRP.icm) (y : ℝ)
      (M : GreensCDRP.PathLaw r t), is_icm_dirac_polymer (Z ω) r t hrt f.1 y M →
      ∀ η : ℝ, η ∈ Set.Ioo 0 (1 / 2) →
        M.toMeasure {X | GreensCDRP.pathHolderSeminorm η X < ⊤} = 1 :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZErgodicity.icm_dirac_polymer_holder_ae_provider P W hW Z hZ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZErgodicity

end
-- FROZEN_ANCHOR_SUFFIX_END
