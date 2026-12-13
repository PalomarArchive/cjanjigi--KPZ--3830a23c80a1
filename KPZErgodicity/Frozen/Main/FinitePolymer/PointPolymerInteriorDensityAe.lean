-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GreensCDRP.Setting.GreenFunction
public import GreensCDRP.Frozen.SHE.SheGreen
public import GreensCDRP.Frozen.Assumptions.Superposition
public import GreensCDRP.Frozen.Polymer.IsM2MPolymer
public import GreensCDRP.Noise.SpaceTimeNoise
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import KPZErgodicity.Frozen.Main.FinitePolymer.PiRfKernel
public import KPZErgodicity.Frozen.Main.FinitePolymer.PiRxDensity
public import KPZErgodicity.Main.Polymer.FiniteBoundaryProofs

@[expose] public section

namespace KPZErgodicity

open MeasureTheory
open scoped ENNReal

theorem point_polymer_interior_density_ae
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z) :
    ∀ᵐ ω ∂P, ∀ (r s s' : ℝ) (hrs : r < s) (hss' : s < s') (x w' : ℝ),
      ∃ (hf : Measure.dirac x ∈ GreensCDRP.icm)
        (hpos : 0 < GreensCDRP.sheGreen (Z ω) 1 ⟨(r, x, s', w'), hrs.trans hss'⟩),
        ∃ hden,
        piRfKernel (Z ω) r s s' hrs.le hss' ⟨Measure.dirac x, hf⟩ w' hden =
          volume.withDensity (fun w => ENNReal.ofReal
            (piRxDensity (Z ω) r s s' hrs hss' x w w' hpos)) ∧
        Integrable (fun w => piRxDensity (Z ω) r s s' hrs hss' x w w' hpos) ∧
        (∫ w, piRxDensity (Z ω) r s s' hrs hss' x w w' hpos) = 1 :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZErgodicity.point_polymer_interior_density_ae_provider P W hW Z hZ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZErgodicity

end
-- FROZEN_ANCHOR_SUFFIX_END
