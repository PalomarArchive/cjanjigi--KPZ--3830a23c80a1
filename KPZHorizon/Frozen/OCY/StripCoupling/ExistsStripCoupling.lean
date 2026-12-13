-- FROZEN_ANCHOR_PREFIX_BEGIN
module
public import KPZHorizon.Frozen.OCY.Mild.YSd
public import KPZHorizon.Frozen.OCY.Chaos.SdChaosTerm
public import KPZHorizon.Frozen.OCY.StripCoupling.SignedSdRowInterval
public import KPZHorizon.Frozen.OCY.StripCoupling.StripLift
public import KPZHorizon.Frozen.OCY.StripCoupling.StripChaosKernel
public import PathLaws.Frozen.BI.P2TwoSided.IsTwoSidedBrownianReal
public import GreensCDRP.Noise.SpaceTimeNoise
public import GreensCDRP.Frozen.Assumptions.MultipleWienerIntegral
import KPZHorizon.Provider.OCY.StripCoupling.ExistsStripCoupling

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open PathLaws.Polymer.SemiDiscrete

namespace KPZHorizon

theorem exists_strip_coupling {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (W : GreensCDRP.SpaceTimeNoise Ω)
    (hW : GreensCDRP.IsWhiteNoise P W) :
    ∃ S : Lp ℝ 2 sdNoiseMeasure →ₗᵢ[ℝ] Lp ℝ 2 (volume : Measure (ℝ × ℝ)),
      (∀ f : Lp ℝ 2 sdNoiseMeasure,
        (S f : ℝ × ℝ → ℝ) =ᵐ[volume] stripLift (f : ℤ × ℝ → ℝ)) ∧
      GaussianAnalysis.IsWhiteNoise sdNoiseMeasure P (fun f => W (S f)) ∧
    ∃ B : ℤ → Ω → C(ℝ, ℝ),
      (∀ r, Measurable (B r)) ∧
      (∀ r, PathLaws.IsTwoSidedBrownianReal (B r) P) ∧ iIndepFun B P ∧
      (∀ (r : ℤ) (u : ℝ),
        (fun ω => B r ω u) =ᵐ[P] W (S (signedSdRowInterval r u))) ∧
      (∀ (r : ℤ) (a b : ℝ), a ≤ b →
        W (S (sdRowInterval r a b)) =ᵐ[P] fun ω => B r ω b - B r ω a) ∧
    ∃ I : (k : ℕ) → Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)) →L[ℝ] Lp ℝ 2 P,
      (∀ k, GreensCDRP.IsMultipleWienerIntegral P W k (I k)) ∧
    ∃ J : (k : ℕ) → SdMultipleIntegral P (fun f => W (S f)) k,
    ∃ hKsd : ∀ (k : ℕ) (mn : LevelInterval) (xy : OrderedEndpoints),
        MemLp (sdChaosKernel k mn xy) 2
          (Measure.pi (fun _ : Fin k => sdNoiseMeasure)),
    ∃ hK : ∀ (k : ℕ) (mn : LevelInterval) (xy : OrderedEndpoints),
        MemLp (stripChaosKernel k mn xy) 2 volume,
      (∀ (k : ℕ) (mn : LevelInterval) (xy : OrderedEndpoints),
        sdChaosTerm P k (J k) mn xy (hKsd k mn xy) =
          I k ((hK k mn xy).toLp (stripChaosKernel k mn xy))) ∧
      ∀ (γ : InverseTemperature) (mn : LevelInterval) (xy : OrderedEndpoints),
        ∃ hY : MemLp (fun ω => ySd (fun r => B r ω) γ mn xy) 2 P,
          HasSum (fun k => γ.1 ^ k •
            I k ((hK k mn xy).toLp (stripChaosKernel k mn xy)))
            (hY.toLp (fun ω => ySd (fun r => B r ω) γ mn xy)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZHorizon.exists_strip_coupling_provider P W hW
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZHorizon

end
-- FROZEN_ANCHOR_SUFFIX_END
