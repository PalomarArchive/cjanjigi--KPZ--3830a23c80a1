module

public import KPZHorizon.OCY.ScaledChaosUniformTails

/-! Provider for H, Zbsumsmall and N_term_tail, with KH-E28 and KH-E48. -/

@[expose] public section

open MeasureTheory Filter Topology
open PathLaws.Polymer.SemiDiscrete

namespace KPZHorizon

/-- H, Zbsumsmall and N_term_tail: both chaos expansions have common small
L² tails, with positive endpoint gaps eventually in the scale. -/
theorem scaled_chaos_uniform_tails_provider {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (W : GreensCDRP.SpaceTimeNoise Ω)
    (hW : GreensCDRP.IsWhiteNoise P W)
    (I : (k : ℕ) → Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)) →L[ℝ] Lp ℝ 2 P)
    (hI : ∀ k, GreensCDRP.IsMultipleWienerIntegral P W k (I k))
    (β : ℝ) (hβ : 0 < β) (βN : ℕ+ → InverseTemperature)
    (hβN : Tendsto (fun N : ℕ+ => (N : ℝ) ^ (1 / 4 : ℝ) * (βN N).1) atTop (𝓝 β))
    (p : ↥GreensCDRP.strictTimeOrderedQuadruples) :
    ∃ hK : ∀ (k : ℕ) (N : ℕ+), MemLp (scaledChaosKernel k N p) 2 volume,
    ∃ hR : ∀ k : ℕ,
        MemLp (GreensCDRP.rhoK k p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2) 2 volume,
      ∀ ε : ℝ, 0 < ε → ∃ K₀ : ℕ, ∃ N₀ : ℕ+, ∀ N : ℕ+, N₀ ≤ N →
        0 < ⌊p.1.2.2.1 * (N : ℝ)⌋ - ⌊p.1.1 * (N : ℝ)⌋ ∧
        ocyBrownianCoordinate N p.1.1 p.1.2.1 <
          ocyBrownianCoordinate N p.1.2.2.1 p.1.2.2.2 ∧
        ∃ U V : Lp ℝ 2 P,
          HasSum (fun j : ℕ =>
            ((N : ℝ) ^ (1 / 4 : ℝ) * (βN N).1) ^ (K₀ + 1 + j) •
              scaledChaosTerm P (K₀ + 1 + j) (I (K₀ + 1 + j)) N p
                (hK (K₀ + 1 + j) N)) U ∧
          HasSum (fun j : ℕ => β ^ (K₀ + 1 + j) •
            greenChaosTerm P (K₀ + 1 + j) (I (K₀ + 1 + j)) p (hR (K₀ + 1 + j))) V ∧
          Integrable (fun ω => U ω ^ 2) P ∧ Integrable (fun ω => V ω ^ 2) P ∧
          (∫ ω, U ω ^ 2 ∂P) < ε ^ 2 ∧ (∫ ω, V ω ^ 2 ∂P) < ε ^ 2 :=
  ScaledChaos.uniform_tails_impl P W hW I hI β hβ βN hβN p

end KPZHorizon

end
