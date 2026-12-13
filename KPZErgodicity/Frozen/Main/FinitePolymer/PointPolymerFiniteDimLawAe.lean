-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GreensCDRP.Setting.GreenFunction
public import GreensCDRP.Frozen.SHE.SheGreen
public import GreensCDRP.Frozen.Assumptions.Superposition
public import GreensCDRP.Frozen.Polymer.IsM2MPolymer
public import GreensCDRP.Noise.SpaceTimeNoise
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Frozen.Polymer.M2MFiniteDimLaw
public import KPZErgodicity.Frozen.Main.FinitePolymer.IsIcmDiracPolymer
public import KPZErgodicity.Main.Polymer.FiniteBoundaryProofsAux

@[expose] public section

namespace KPZErgodicity

open MeasureTheory
open scoped ENNReal

theorem point_polymer_finite_dim_law_ae
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z) :
    ∀ᵐ ω ∂P, ∀ (r x t y : ℝ) (hrt : r < t) (M : GreensCDRP.PathLaw r t),
      is_icm_dirac_polymer (Z ω) r t hrt (Measure.dirac x) y M →
      ∀ (k : ℕ) (τ : Fin (k + 2) → ↥(Set.Icc r t)) (hτ : StrictMono τ),
        (τ 0).1 = r → (τ (Fin.last (k + 1))).1 = t → ∃ hden hstep,
          M.toMeasure.map (fun X => fun i : Fin k => X (τ i.succ.castSucc)) =
            GreensCDRP.p2pFiniteDimLaw (Z ω) 1 x y (fun i => (τ i).1)
              ((Subtype.strictMono_coe _).comp hτ) hden hstep :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZErgodicity.point_polymer_finite_dim_law_ae_provider P W hW Z hZ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZErgodicity

end
-- FROZEN_ANCHOR_SUFFIX_END
