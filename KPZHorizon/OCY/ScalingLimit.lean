module

public import KPZHorizon.OCY.ScalingCommonSeries
public import KPZHorizon.OCY.ScalingReadouts
public import KPZHorizon.OCY.ScalingSeriesConvergence

/-! # Common-noise OCY scaling limit

H, thm:OCYtoSHE, with KH-E28 and KH-E45–49.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open PathLaws.Polymer.SemiDiscrete

namespace KPZHorizon

/-- H, thm:OCYtoSHE: the common row and Green expansions converge in L²
at every strictly time ordered endpoint, retaining their jointly measurable readouts. -/
theorem exists_ocy_scaling_coupling_impl {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (W : GreensCDRP.SpaceTimeNoise Ω)
    (hW : GreensCDRP.IsWhiteNoise P W)
    (β : ℝ) (hβ : 0 < β) (βN : ℕ+ → InverseTemperature)
    (hβN : Tendsto (fun N : ℕ+ => (N : ℝ) ^ (1 / 4 : ℝ) * (βN N).1) atTop (𝓝 β)) :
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
      Measurable (fun q : ↥GreensCDRP.strictTimeOrderedQuadruples × Ω =>
        GreensCDRP.sheGreen (Z q.2) β q.1) ∧
      (∀ N : ℕ+, Measurable
        (fun q : ↥GreensCDRP.strictTimeOrderedQuadruples × Ω =>
          scaledOcyKernel (fun r => B N r q.2) (βN N) N q.1)) ∧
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
            (hZ.toLp (fun ω => GreensCDRP.sheGreen (Z ω) β p))) ∧
        (∀ k : ℕ,
          (∀ N : ℕ+, Integrable (fun ω =>
            ((scaledChaosTerm P k (I k) N p (hK k N p) -
              greenChaosTerm P k (I k) p (hR k p) : Lp ℝ 2 P) ω) ^ 2) P) ∧
          Tendsto (fun N : ℕ+ => ∫ ω,
            ((scaledChaosTerm P k (I k) N p (hK k N p) -
              greenChaosTerm P k (I k) p (hR k p) : Lp ℝ 2 P) ω) ^ 2 ∂P) atTop (𝓝 0)) ∧
        (∀ N : ℕ+, Integrable (fun ω =>
          |scaledOcyKernel (fun r => B N r ω) (βN N) N p -
            GreensCDRP.sheGreen (Z ω) β p| ^ 2) P) ∧
        Tendsto (fun N : ℕ+ => ∫ ω,
          |scaledOcyKernel (fun r => B N r ω) (βN N) N p -
            GreensCDRP.sheGreen (Z ω) β p| ^ 2 ∂P) atTop (𝓝 0) ∧
        TendstoInDistribution
          (fun (N : ℕ+) ω => scaledOcyKernel (fun r => B N r ω) (βN N) N p) atTop
          (fun ω => GreensCDRP.sheGreen (Z ω) β p) (fun _ => P) P := by
  -- WNtrans and the two full expansions use the same rows, field and Wiener maps.
  obtain ⟨S, hS, B, hBmeas, hB, hindep, hmod, hrow, Z, hZ,
    I, hI, hK, hR, hzeroK, hzeroR, hseries⟩ :=
    exists_ocy_scaling_series P W hW β hβ βN
  -- Keep the actual jointly measurable readouts on this already chosen coupling.
  refine ⟨S, hS, B, hBmeas, hB, hindep, hmod, hrow, Z, hZ,
    measurable_she_green_readout Z hZ.1 β,
    fun N => measurable_scaled_ocy_readout (B N) (hBmeas N) (βN N) N,
    I, hI, hK, hR, hzeroK, hzeroR, fun p => ?_⟩
  obtain ⟨hpre, hgreen⟩ := hseries p
  choose hZN hsumN using hpre
  obtain ⟨hZG, hsumG⟩ := hgreen
  -- L2diffWN and L2decomp give the limit of these exact L² series sums.
  have hlimit := ScalingConvergence.series_tendsto P W hW I hI β hβ βN hβN p
    (fun k N => hK k N p) (fun k => hR k p)
    (fun N => (hZN N).toLp (fun ω => scaledOcyKernel (fun r => B N r ω) (βN N) N p))
    (hZG.toLp (fun ω => GreensCDRP.sheGreen (Z ω) β p)) hsumN hsumG
  -- Restore the actual versions and retain every per-order integrability clause.
  have hactual := ScalingConvergence.readout_convergence P
    (fun N ω => scaledOcyKernel (fun r => B N r ω) (βN N) N p)
    (fun ω => GreensCDRP.sheGreen (Z ω) β p) hZN hZG hlimit
  exact ⟨fun N => ⟨hZN N, hsumN N⟩, ⟨hZG, hsumG⟩,
    fun k => ScalingConvergence.fixed_order_sq_tendsto P W hW k (I k) (hI k) p
      (fun N => hK k N p) (hR k p), hactual⟩

end KPZHorizon

end
