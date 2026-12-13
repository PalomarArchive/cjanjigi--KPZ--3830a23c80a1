module

public import KPZHorizon.OCY.BoundaryTuples
public import KPZHorizon.OCY.ScalingLimit

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open PathLaws.Polymer.SemiDiscrete

namespace KPZHorizon

/-- H `lem:L1conv_bd`, `ZZf8`, KH-E51: retain the common OCY coupling
and apply the scalar and finite-tuple boundary estimates to those same witnesses. -/
theorem exists_ocy_boundary_coupling_provider {Ω : Type*} [MeasurableSpace Ω]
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
    ∃ Z : GreensCDRP.NormalizedGreenField Ω,
      GreensCDRP.IsNormalizedGreenField P W Z ∧
      Measurable (fun q : ↥GreensCDRP.strictTimeOrderedQuadruples × Ω =>
        GreensCDRP.sheGreen (Z q.2) β q.1) ∧
      (∀ N : ℕ+, Measurable
        (fun q : ↥GreensCDRP.strictTimeOrderedQuadruples × Ω =>
          scaledOcyKernel (fun r => B N r q.2) (βN N) N q.1)) ∧
      (∀ p : ↥GreensCDRP.strictTimeOrderedQuadruples,
        (∀ N : ℕ+, Integrable (fun ω =>
          |scaledOcyKernel (fun r => B N r ω) (βN N) N p -
            GreensCDRP.sheGreen (Z ω) β p| ^ 2) P) ∧
        Tendsto (fun N : ℕ+ => ∫ ω,
          |scaledOcyKernel (fun r => B N r ω) (βN N) N p -
            GreensCDRP.sheGreen (Z ω) β p| ^ 2 ∂P) atTop (𝓝 0)) ∧
      (∀ f : Ω → ℝ → ℝ,
        Measurable (Function.uncurry f) → (∀ (ω : Ω) (x : ℝ), 0 < f ω x) →
        boundary_mean_growth P f →
        (∀ N : ℕ+, IndepFun f (fun ω p =>
          scaledOcyKernel (fun r => B N r ω) (βN N) N p) P) →
        IndepFun f (fun ω => GreensCDRP.sheGreen (Z ω) β) P →
        ∀ (t y : ℝ) (ht : 0 < t),
        ∃ N₀ : ℕ+, ∃ U : ℕ+ → Ω → ℝ, ∃ V : Ω → ℝ,
          (∀ N : ℕ+, AEMeasurable (U N) P) ∧ Integrable V P ∧
          (∀ᵐ ω ∂P, GreensCDRP.she_solution_value (Z ω) β 0 t y ht (f ω) (V ω)) ∧
          (∀ᵐ ω ∂P, ∀ N : ℕ+, N₀ ≤ N →
            scaled_ocy_boundary_value (fun r => B N r ω) (βN N) N t y ht (f ω) (U N ω)) ∧
          (∀ N : ℕ+, N₀ ≤ N → Integrable (U N) P ∧
            Integrable (fun ω => |U N ω - V ω|) P) ∧
          Tendsto (fun N : ℕ+ => ∫ ω, |U N ω - V ω| ∂P) atTop (𝓝 0)) ∧
      (∀ (k : ℕ) (f : Fin k → Ω → ℝ → ℝ),
        (∀ i : Fin k, Measurable (Function.uncurry (f i))) →
        (∀ (i : Fin k) (ω : Ω) (x : ℝ), 0 < f i ω x) →
        (∀ i : Fin k, boundary_mean_growth P (f i)) →
        (∀ (i : Fin k) (N : ℕ+), IndepFun (f i) (fun ω p =>
          scaledOcyKernel (fun r => B N r ω) (βN N) N p) P) →
        (∀ i : Fin k, IndepFun (f i) (fun ω => GreensCDRP.sheGreen (Z ω) β) P) →
        ∀ (t : ℝ) (ht : 0 < t) (m : ℕ) (y : Fin m → ℝ),
        ∃ N₀ : ℕ+, ∃ U : ℕ+ → Ω → Fin k → Fin m → ℝ,
        ∃ V : Ω → Fin k → Fin m → ℝ,
          (∀ N : ℕ+, AEMeasurable (U N) P) ∧
          (∀ (i : Fin k) (j : Fin m), Integrable (fun ω => V ω i j) P) ∧
          (∀ᵐ ω ∂P, ∀ (i : Fin k) (j : Fin m),
            GreensCDRP.she_solution_value (Z ω) β 0 t (y j) ht (f i ω) (V ω i j)) ∧
          (∀ᵐ ω ∂P, ∀ N : ℕ+, N₀ ≤ N → ∀ (i : Fin k) (j : Fin m),
            scaled_ocy_boundary_value (fun r => B N r ω) (βN N) N t (y j) ht
              (f i ω) (U N ω i j)) ∧
          (∀ N : ℕ+, N₀ ≤ N →
            (∀ (i : Fin k) (j : Fin m), Integrable (fun ω => U N ω i j) P) ∧
            Integrable (fun ω => ∑ i : Fin k, ∑ j : Fin m,
              |U N ω i j - V ω i j|) P) ∧
          Tendsto (fun N : ℕ+ => ∫ ω,
            ∑ i : Fin k, ∑ j : Fin m, |U N ω i j - V ω i j| ∂P) atTop (𝓝 0) ∧
          TendstoInDistribution U atTop V (fun _ => P) P) :=
by
  -- Choose the strip maps, rows and Green field once from the accepted OCY limit.
  obtain ⟨S, hS, B, hBmeas, hB, hBind, hmod, _, Z, hZ, hZm, hBm,
    _, _, _, _, _, _, hseries⟩ :=
    exists_ocy_scaling_coupling_impl P W hW β hβ βN hβN
  have hL2 (p : ↥GreensCDRP.strictTimeOrderedQuadruples) :=
    And.intro (hseries p).2.2.2.1 (hseries p).2.2.2.2.1
  refine ⟨S, hS, B, hBmeas, hB, hBind, hmod, Z, hZ, hZm, hBm, hL2, ?_, ?_⟩
  · exact ocy_boundary_l1_tendsto P W hW β hβ βN B hBmeas hB hBind Z hZ hZm hBm hL2
  · exact ocy_boundary_tuples_tendsto P W hW β hβ βN B hBmeas hB hBind Z hZ hZm hBm hL2

end KPZHorizon

end
