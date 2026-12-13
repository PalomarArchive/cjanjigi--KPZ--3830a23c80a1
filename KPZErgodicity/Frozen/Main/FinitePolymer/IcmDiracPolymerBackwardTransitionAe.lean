-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GreensCDRP.Setting.GreenFunction
public import GreensCDRP.Frozen.SHE.SheGreen
public import GreensCDRP.Frozen.Assumptions.Superposition
public import GreensCDRP.Frozen.Polymer.IsM2MPolymer
public import GreensCDRP.Noise.SpaceTimeNoise
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import KPZErgodicity.Frozen.Main.FinitePolymer.IsIcmDiracPolymer
public import KPZErgodicity.Frozen.Main.FinitePolymer.PiRfKernel

public import KPZErgodicity.Frozen.Main.FinitePolymer.PolymerFutureSigma
public import KPZErgodicity.Main.Polymer.FiniteBoundaryProofs

@[expose] public section

namespace KPZErgodicity

open MeasureTheory
open scoped ENNReal

theorem icm_dirac_polymer_backward_transition_ae
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z) :
    ∀ᵐ ω ∂P, ∀ (r t : ℝ) (hrt : r < t) (f : ↥GreensCDRP.icm) (y : ℝ)
      (M : GreensCDRP.PathLaw r t), is_icm_dirac_polymer (Z ω) r t hrt f.1 y M →
      ∀ (s s' : ℝ) (hrs : r ≤ s) (hss' : s < s') (hs't : s' ≤ t),
        ∃ (hden : ∀ w' : ℝ,
          Integrable (fun x => GreensCDRP.sheGreen (Z ω) 1
            ⟨(r, x, s', w'), hrs.trans_lt hss'⟩) f.1 ∧
          0 < GreensCDRP.superposition (Z ω) 1 r s' w' (hrs.trans_lt hss') f.1 ∧
          GreensCDRP.superposition (Z ω) 1 r s' w' (hrs.trans_lt hss') f.1 < ⊤),
          (∀ w', IsProbabilityMeasure
            (piRfKernel (Z ω) r s s' hrs hss' f w' (hden w'))) ∧
          ∀ F : ℝ → ℝ, Measurable F → (∃ C : ℝ, ∀ w, |F w| ≤ C) →
            let ambient : MeasurableSpace (GreensCDRP.Path r t) := inferInstance
            let future := polymerFutureSigma r s' t (hrs.trans hss'.le)
            letI : MeasurableSpace (GreensCDRP.Path r t) := ambient
            let test : GreensCDRP.Path r t → ℝ := fun X =>
              F (X ⟨s, hrs, hss'.le.trans hs't⟩)
            let predicted : GreensCDRP.Path r t → ℝ := fun X =>
              ∫ w, F w ∂(piRfKernel (Z ω) r s s' hrs hss' f
                (X ⟨s', hrs.trans hss'.le, hs't⟩)
                (hden (X ⟨s', hrs.trans hss'.le, hs't⟩)))
            future ≤ ambient ∧
            (∀ w', Integrable F (piRfKernel (Z ω) r s s' hrs hss' f w' (hden w'))) ∧
            Integrable test M.toMeasure ∧ Integrable predicted M.toMeasure ∧
            @Measurable _ _ future inferInstance predicted ∧
            condExp future M.toMeasure test =ᵐ[M.toMeasure] predicted :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZErgodicity.icm_dirac_polymer_backward_transition_ae_provider P W hW Z hZ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZErgodicity

end
-- FROZEN_ANCHOR_SUFFIX_END
