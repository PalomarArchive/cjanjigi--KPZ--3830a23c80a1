-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GreensCDRP.Setting.GreenFunction
public import GreensCDRP.Frozen.SHE.SheGreen
public import GreensCDRP.Frozen.Assumptions.Superposition
public import GreensCDRP.Frozen.Polymer.IsM2MPolymer
public import GreensCDRP.Noise.SpaceTimeNoise
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import KPZErgodicity.Frozen.Main.FinitePolymer.IsIcmDiracPolymer
public import KPZErgodicity.Main.Polymer.FiniteBoundaryProofs

@[expose] public section

namespace KPZErgodicity

open MeasureTheory
open scoped ENNReal

theorem icm_dirac_polymer_condExp_segment_ae
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z) :
    ∀ᵐ ω ∂P, ∀ (r u v t : ℝ) (hru : r < u) (huv : u < v) (hvt : v < t)
      (f : ↥GreensCDRP.icm) (y : ℝ) (M : GreensCDRP.PathLaw r t),
      is_icm_dirac_polymer (Z ω) r t (hru.trans (huv.trans hvt)) f.1 y M →
      ∀ Qseg : ℝ → ℝ → GreensCDRP.PathLaw u v,
        (∀ a b, GreensCDRP.IsP2PPolymer (Z ω) 1 u a v b huv (Qseg a b)) →
      ∀ F : GreensCDRP.Path u v → ℝ, Measurable F →
        (∃ C : ℝ, ∀ X, |F X| ≤ C) →
        let ambient : MeasurableSpace (GreensCDRP.Path r t) := inferInstance
        let outside := GreensCDRP.outsidePathSigma hru huv hvt
        letI : MeasurableSpace (GreensCDRP.Path r t) := ambient
        let test : GreensCDRP.Path r t → ℝ := fun X =>
          F (GreensCDRP.restrictPath hru.le hvt.le X)
        let predicted : GreensCDRP.Path r t → ℝ := fun X =>
          ∫ Y, F Y ∂(Qseg (X ⟨u, hru.le, (huv.trans hvt).le⟩)
            (X ⟨v, (hru.trans huv).le, hvt.le⟩)).toMeasure
        outside ≤ ambient ∧ (∀ a b, Integrable F (Qseg a b).toMeasure) ∧
        Integrable test M.toMeasure ∧ Integrable predicted M.toMeasure ∧
        @Measurable _ _ outside inferInstance predicted ∧
        condExp outside M.toMeasure test =ᵐ[M.toMeasure] predicted :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZErgodicity.icm_dirac_polymer_condExp_segment_ae_provider P W hW Z hZ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZErgodicity

end
-- FROZEN_ANCHOR_SUFFIX_END
