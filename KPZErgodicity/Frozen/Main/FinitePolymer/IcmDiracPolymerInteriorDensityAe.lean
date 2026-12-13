-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GreensCDRP.Setting.GreenFunction
public import GreensCDRP.Frozen.SHE.SheGreen
public import GreensCDRP.Frozen.Assumptions.Superposition
public import GreensCDRP.Frozen.Polymer.IsM2MPolymer
public import GreensCDRP.Noise.SpaceTimeNoise
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import KPZErgodicity.Frozen.Main.FinitePolymer.PiRfInteriorDensity
public import KPZErgodicity.Frozen.Main.FinitePolymer.PiRfKernel
public import KPZErgodicity.Main.Polymer.FiniteBoundaryProofs

@[expose] public section

namespace KPZErgodicity

open MeasureTheory
open scoped ENNReal

theorem icm_dirac_polymer_interior_density_ae
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z) :
    ∀ᵐ ω ∂P, ∀ (r s s' : ℝ) (hrs : r < s) (hss' : s < s')
      (f : ↥GreensCDRP.icm) (w' : ℝ),
      ∃ (hnum : ∀ w : ℝ,
          Integrable (fun x => GreensCDRP.sheGreen (Z ω) 1 ⟨(r, x, s, w), hrs⟩) f.1 ∧
          0 < GreensCDRP.superposition (Z ω) 1 r s w hrs f.1 ∧
          GreensCDRP.superposition (Z ω) 1 r s w hrs f.1 < ⊤), ∃ hden,
        piRfKernel (Z ω) r s s' hrs.le hss' f w' hden =
          volume.withDensity (fun w => ENNReal.ofReal
            (piRfInteriorDensity (Z ω) r s s' hrs hss' f w w' (hnum w) hden)) ∧
        Integrable (fun w =>
          piRfInteriorDensity (Z ω) r s s' hrs hss' f w w' (hnum w) hden) ∧
        (∫ w, piRfInteriorDensity (Z ω) r s s' hrs hss' f w w' (hnum w) hden) = 1 :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZErgodicity.icm_dirac_polymer_interior_density_ae_provider P W hW Z hZ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZErgodicity

end
-- FROZEN_ANCHOR_SUFFIX_END
