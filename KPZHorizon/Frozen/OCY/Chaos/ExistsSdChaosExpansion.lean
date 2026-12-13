-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZHorizon.Frozen.OCY.Chaos.SdChaosRemainder
public import KPZHorizon.Frozen.OCY.Chaos.SdRowInterval
public import KPZHorizon.Frozen.OCY.Mild.YSdForward
public import PathLaws.Frozen.KH.PoissonSimplex.Q
public import PathLaws.Frozen.BI.P2TwoSided.IsTwoSidedBrownianReal
public import GaussianAnalysis.Frozen.KH.MultipleIntegralOrderedNorm.IsAtomlessMeasure
import KPZHorizon.Provider.OCY.Chaos.ExistsSdChaosExpansion

@[expose] public section

open MeasureTheory
open PathLaws.Polymer.SemiDiscrete
open GaussianAnalysis
open ProbabilityTheory PathLaws
open scoped NNReal

namespace KPZHorizon

theorem exists_sd_chaos_expansion {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (B : ℤ → Ω → C(ℝ, ℝ)) (hBmeas : ∀ r, Measurable (B r))
    (hB : ∀ r, IsTwoSidedBrownianReal (B r) P) (hindep : iIndepFun B P) :
    ∃ W : Lp ℝ 2 sdNoiseMeasure → Ω → ℝ,
      IsWhiteNoise sdNoiseMeasure P W ∧
      GaussianAnalysis.MultipleIntegral.IsAtomlessMeasure sdNoiseMeasure ∧
      (∀ (r : ℤ) (a b : ℝ), a ≤ b →
        W (sdRowInterval r a b) =ᵐ[P] fun ω => B r ω b - B r ω a) ∧
    ∃ I : (k : ℕ) → SdMultipleIntegral P W k,
    ∃ hK : ∀ (k : ℕ) (mn : LevelInterval) (xy : OrderedEndpoints),
        MemLp (sdChaosKernel k mn xy) 2
          (Measure.pi (fun _ : Fin k => sdNoiseMeasure)),
      (∀ (mn : LevelInterval) (xy : OrderedEndpoints),
        sdChaosTerm P 0 (I 0) mn xy (hK 0 mn xy) =
          (PathLaws.Poisson.q (mn.1.2 - mn.1.1) (xy.1.2 - xy.1.1)) •
            Lp.const 2 P (1 : ℝ)) ∧
      (∀ (mn : LevelInterval) (x : ℝ) (k : ℕ), 1 ≤ k →
        sdChaosTerm P k (I k) mn ⟨(x, x), le_rfl⟩ (hK k mn _) = 0) ∧
      (∀ (k : ℕ) (mn : LevelInterval) (xy : OrderedEndpoints),
        Integrable (fun ω =>
          (sdChaosTerm P k (I k) mn xy (hK k mn xy) : Ω → ℝ) ω ^ 2) P ∧
        Integrable (fun z => sdChaosKernel k mn xy z ^ 2)
          (Measure.pi (fun _ : Fin k => sdNoiseMeasure)) ∧
        (∫ ω, (sdChaosTerm P k (I k) mn xy (hK k mn xy) : Ω → ℝ) ω ^ 2 ∂P) =
          ∫ z, sdChaosKernel k mn xy z ^ 2
            ∂Measure.pi (fun _ : Fin k => sdNoiseMeasure)) ∧
      (∀ (k : ℕ) (m : ℤ) (xy : OrderedEndpoints),
        Integrable (fun ω =>
          (sdChaosTerm P k (I k) ⟨(m, m), le_rfl⟩ xy
            (hK k ⟨(m, m), le_rfl⟩ xy) : Ω → ℝ) ω ^ 2) P ∧
        (∫ ω, (sdChaosTerm P k (I k) ⟨(m, m), le_rfl⟩ xy
          (hK k ⟨(m, m), le_rfl⟩ xy) : Ω → ℝ) ω ^ 2 ∂P) =
          PathLaws.Poisson.q 0 (xy.1.2 - xy.1.1) ^ 2 *
            (xy.1.2 - xy.1.1) ^ k / (k.factorial : ℝ)) ∧
      (∀ (k j : ℕ), k ≠ j → ∀ (mn : LevelInterval) (xy : OrderedEndpoints),
        Integrable (fun ω =>
          (sdChaosTerm P k (I k) mn xy (hK k mn xy) : Ω → ℝ) ω *
            (sdChaosTerm P j (I j) mn xy (hK j mn xy) : Ω → ℝ) ω) P ∧
        (∫ ω, (sdChaosTerm P k (I k) mn xy (hK k mn xy) : Ω → ℝ) ω *
          (sdChaosTerm P j (I j) mn xy (hK j mn xy) : Ω → ℝ) ω ∂P) = 0) ∧
      ∀ (γ : InverseTemperature) (mn : LevelInterval) (xy : OrderedEndpoints),
        ∃ hY : MemLp (fun ω => ySd (fun r => B r ω) γ mn xy) 2 P,
          HasSum (fun k => γ.1 ^ k • sdChaosTerm P k (I k) mn xy (hK k mn xy))
            (hY.toLp (fun ω => ySd (fun r => B r ω) γ mn xy)) ∧
          Integrable (fun ω => ySd (fun r => B r ω) γ mn xy ^ 2) P ∧
          Summable (fun k => γ.1 ^ (2 * k) *
            ∫ ω, (sdChaosTerm P k (I k) mn xy (hK k mn xy) : Ω → ℝ) ω ^ 2 ∂P) ∧
          ((∫ ω, ySd (fun r => B r ω) γ mn xy ^ 2 ∂P) =
            ∑' k, γ.1 ^ (2 * k) *
              ∫ ω, (sdChaosTerm P k (I k) mn xy (hK k mn xy) : Ω → ℝ) ω ^ 2 ∂P) ∧
          ∃ M : ℝ, 0 ≤ M ∧
            (∀ (j : Set.Icc mn.1.1 mn.1.2) (u : ℝ≥0),
              (u : ℝ) ≤ xy.1.2 - xy.1.1 →
                Integrable (fun ω => ySdForward B γ mn j xy.1.1 u ω ^ 2) P ∧
                (∫ ω, ySdForward B γ mn j xy.1.1 u ω ^ 2 ∂P) ≤ M) ∧
            ∀ k : ℕ,
              Integrable (fun ω =>
                sdChaosRemainder P B γ mn xy I (fun l => hK l mn xy) k ω ^ 2) P ∧
              (∫ ω, sdChaosRemainder P B γ mn xy I (fun l => hK l mn xy) k ω ^ 2 ∂P) ≤
                M * (γ.1 ^ 2 * ((mn.1.2 - mn.1.1 : ℝ) + 1) *
                  (xy.1.2 - xy.1.1)) ^ k / (k.factorial : ℝ) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZHorizon.exists_sd_chaos_expansion_provider P B hBmeas hB hindep
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZHorizon

end
-- FROZEN_ANCHOR_SUFFIX_END
