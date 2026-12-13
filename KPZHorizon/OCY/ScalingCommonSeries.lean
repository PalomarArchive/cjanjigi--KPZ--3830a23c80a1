module

public import KPZHorizon.OCY.ScalingSeriesTerms
public import KPZHorizon.SHE.GreenLaw

/-! # Common-noise prelimit and Green chaos series

H, prelimit_chaos and SHEchaos_rep, with KH-E46 and KH-E48.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory GaussianAnalysis Filter Topology
open PathLaws.Polymer.SemiDiscrete

namespace KPZHorizon

/-- One noise, one Green field and one family of Wiener maps realize both full
chaos expansions for all scales and endpoints in H, prelimit_chaos and
SHEchaos_rep. The zeroth terms are pN and the heat kernel (KH-E46 and KH-E48).
The temperature sequence need not converge for these expansions. -/
theorem exists_ocy_scaling_series {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (W : GreensCDRP.SpaceTimeNoise Ω)
    (hW : GreensCDRP.IsWhiteNoise P W)
    (β : ℝ) (hβ : 0 < β) (βN : ℕ+ → InverseTemperature) :
    ∃ S : (N : ℕ+) → Lp ℝ 2 sdNoiseMeasure →ₗᵢ[ℝ]
        Lp ℝ 2 (volume : Measure (ℝ × ℝ)),
      (∀ (N : ℕ+) (f : Lp ℝ 2 sdNoiseMeasure),
        (S N f : ℝ × ℝ → ℝ) =ᵐ[volume] scaledStripLift N (f : ℤ × ℝ → ℝ)) ∧
    ∃ B : ℕ+ → ℤ → Ω → C(ℝ, ℝ),
      (∀ (N : ℕ+) (r : ℤ), Measurable (B N r)) ∧
      (∀ (N : ℕ+) (r : ℤ), PathLaws.IsTwoSidedBrownianReal (B N r) P) ∧
      (∀ N : ℕ+, iIndepFun (B N) P) ∧
      (∀ (N : ℕ+) (r : ℤ) (u : ℝ),
        (fun ω => B N r ω u) =ᵐ[P] W (S N (signedSdRowInterval r u))) ∧
      (∀ (N : ℕ+) (r : ℤ) (a b : ℝ), a ≤ b →
        W (S N (sdRowInterval r a b)) =ᵐ[P] fun ω => B N r ω b - B N r ω a) ∧
    ∃ Z : GreensCDRP.NormalizedGreenField Ω,
      GreensCDRP.IsNormalizedGreenField P W Z ∧
    ∃ I : (k : ℕ) → Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)) →L[ℝ] Lp ℝ 2 P,
      (∀ k, GreensCDRP.IsMultipleWienerIntegral P W k (I k)) ∧
    ∃ hK : ∀ (k : ℕ) (N : ℕ+) (p : ↥GreensCDRP.strictTimeOrderedQuadruples),
        MemLp (scaledChaosKernel k N p) 2 volume,
    ∃ hR : ∀ (k : ℕ) (p : ↥GreensCDRP.strictTimeOrderedQuadruples),
        MemLp (GreensCDRP.rhoK k p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2) 2 volume,
      (∀ (N : ℕ+) (p : ↥GreensCDRP.strictTimeOrderedQuadruples),
        scaledChaosTerm P 0 (I 0) N p (hK 0 N p) =
          pN N p.1.2.2.1 p.1.2.2.2 p.1.1 p.1.2.1 • Lp.const 2 P (1 : ℝ)) ∧
      (∀ p : ↥GreensCDRP.strictTimeOrderedQuadruples,
        greenChaosTerm P 0 (I 0) p (hR 0 p) =
          GreensCDRP.heat (p.1.2.2.1 - p.1.1) (p.1.2.2.2 - p.1.2.1) •
            Lp.const 2 P (1 : ℝ)) ∧
      ∀ p : ↥GreensCDRP.strictTimeOrderedQuadruples,
        (∀ N : ℕ+,
          ∃ hZN : MemLp (fun ω => scaledOcyKernel (fun r => B N r ω) (βN N) N p) 2 P,
            HasSum (fun k => ((N : ℝ) ^ (1 / 4 : ℝ) * (βN N).1) ^ k •
              scaledChaosTerm P k (I k) N p (hK k N p))
              (hZN.toLp (fun ω => scaledOcyKernel (fun r => B N r ω) (βN N) N p))) ∧
        (∃ hZ : MemLp (fun ω => GreensCDRP.sheGreen (Z ω) β p) 2 P,
          HasSum (fun k => β ^ k • greenChaosTerm P k (I k) p (hR k p))
            (hZ.toLp (fun ω => GreensCDRP.sheGreen (Z ω) β p))) := by
  -- SHEchaos_rep: choose the continuous field and its entire integral family first.
  obtain ⟨Z, hZ, _⟩ := GreenLaw.exists_positive_green P W hW
  obtain ⟨I, hI, hgreen⟩ := GreenLaw.chaos_expansion P W hW Z hZ
  -- WNtrans: all sheared rows and integral isometries use this same W.
  obtain ⟨S, U, hS, hU, hwhite, htransport, B, hBmeas, hB, hindep, hmod, hrow⟩ :=
    StripChaos.exists_scaled_rows P W hW
  let J : (N : ℕ+) → (k : ℕ) → SdMultipleIntegral P (fun f => W (S N f)) k :=
    fun N k => ⟨(I k).comp (U N k).toContinuousLinearMap,
      hwhite N, htransport N k (I k) (hI k)⟩
  let hK := ScaledChaos.kernel_memLp
  let hR := ScaledChaos.green_kernel_memLp
  refine ⟨S, hS, B, hBmeas, hB, hindep, hmod, hrow, Z, hZ, I, hI, hK, hR,
    fun N p => ScalingSeries.scaled_term_zero P W (I 0) (hI 0) N p (hK 0 N p),
    fun p => ScalingSeries.green_term_zero P W (I 0) (hI 0) p (hR 0 p), fun p => ?_⟩
  constructor
  · -- prelimit_chaos: use the ordered row series on the transported I family.
    intro N
    exact ScalingSeries.scaled_hasSum P (B N) (hBmeas N) (hB N) (hindep N)
      (hrow N) (J N) I N (U N) (hU N) (fun _ => rfl) (βN N) p (fun k => hK k N p)
  · -- SHEchaos_rep: identify the positive terms, add order zero and restore the version.
    obtain ⟨V, hV, heq⟩ := hgreen β hβ p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2
    exact ScalingSeries.green_hasSum P W hW I hI β p (fun k => hR k p)
      V hV (fun ω => GreensCDRP.sheGreen (Z ω) β p) heq

end KPZHorizon

end
