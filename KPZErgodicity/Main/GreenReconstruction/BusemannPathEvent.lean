module

public import KPZErgodicity.Main.GreenReconstruction.SignedSpatialMonotonicity
public import KPZErgodicity.Main.GreenReconstruction.SignedSideLimit
public import KPZErgodicity.Main.GreenReconstruction.ReconstructionAdditivity
public import KPZErgodicity.Main.Busemann.OriginalRecoveryEvent

@[expose] public section

open MeasureTheory Filter
open scoped Topology

namespace KPZErgodicity

/-- `original-busemann-path-event`: the common path event follows from
`original_busemann_signed_recovery_event`,
`original_noise_busemann_spatial_slope_monotonicity`,
`original_noise_busemann_additivity`, and
`original_noise_busemann_signed_side_limit`. -/
theorem original_busemann_path_event
    (P : Measure HermiteSobolev.HDual) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (B : HermiteSobolev.HDual → SignedCocycle)
    (hB : is_original_noise_busemann P W Z B) :
    ∃ E : Set HermiteSobolev.HDual,
      @MeasurableSet _ (HermiteSobolev.completedSigma P) E ∧
      HermiteSobolev.completedMeasure P E = 1 ∧ ∀ ω ∈ E,
      (∀ (lam : ℝ) (sig : BusemannSign),
        Continuous (fun q : (ℝ × ℝ) × (ℝ × ℝ) => B ω lam sig q)) ∧
      (∀ t x y mu lam : ℝ, x < y → mu < lam →
        B ω mu .minus ((t,x),(t,y)) ≤ B ω mu .plus ((t,x),(t,y)) ∧
        B ω mu .plus ((t,x),(t,y)) ≤ B ω lam .minus ((t,x),(t,y)) ∧
        B ω lam .minus ((t,x),(t,y)) ≤ B ω lam .plus ((t,x),(t,y)) ∧
        B ω mu .plus ((t,y),(t,x)) ≤ B ω mu .minus ((t,y),(t,x)) ∧
        B ω lam .minus ((t,y),(t,x)) ≤ B ω mu .plus ((t,y),(t,x)) ∧
        B ω lam .plus ((t,y),(t,x)) ≤ B ω lam .minus ((t,y),(t,x))) ∧
      (∀ (lam : ℝ) (sig : BusemannSign) (r x s y t z : ℝ),
        B ω lam sig ((r,x),(s,y)) + B ω lam sig ((s,y),(t,z)) =
          B ω lam sig ((r,x),(t,z))) ∧
      (∀ (s x t y lam : ℝ) (sig : BusemannSign),
        Tendsto (fun mu : ℝ => B ω mu sig ((s,x),(t,y))) (𝓝[<] lam)
          (𝓝 (B ω lam .minus ((s,x),(t,y)))) ∧
        Tendsto (fun mu : ℝ => B ω mu sig ((s,x),(t,y))) (𝓝[>] lam)
          (𝓝 (B ω lam .plus ((s,x),(t,y))))) ∧
      ∀ (r t s x y lam : ℝ) (sig : BusemannSign) (hrt : r < t),
        let g := signedRecoveryIntegrand (Z ω) (B ω lam sig) s x r t y hrt
        Integrable g ∧ 0 < ∫ w, g w ∧
          Real.exp (B ω lam sig ((s,x),(t,y))) = ∫ w, g w := by
  obtain ⟨E, hEm, hE, hrec⟩ := original_busemann_signed_recovery_event P W hW Z hZ B hB
  let : MeasurableSpace HermiteSobolev.HDual := HermiteSobolev.completedSigma P
  let : IsProbabilityMeasure (HermiteSobolev.completedMeasure P) := ⟨measure_univ (μ := P)⟩
  have hEae : ∀ᵐ ω ∂HermiteSobolev.completedMeasure P, ω ∈ E := by
    apply ae_iff.mpr
    exact (prob_compl_eq_zero_iff hEm).mpr hE
  -- Extract one measurable full subset of the common event.
  have hall := hEae.and ((original_noise_busemann_spatial_slope_monotonicity P W hW Z hZ B hB).and
    ((original_noise_busemann_additivity P W Z B hB).and
      (original_noise_busemann_signed_side_limit P W Z B hB)))
  obtain ⟨N, hN, hmN, hnull⟩ := exists_measurable_superset_of_null (ae_iff.mp hall)
  refine ⟨Nᶜ, hmN.compl, (prob_compl_eq_one_iff hmN).mpr hnull, ?_⟩
  intro ω hω
  have hw := not_not.mp (fun hn => hω (hN hn))
  -- Continuity is built into each signed cocycle.
  exact ⟨fun lam sig => (B ω lam sig).continuous, hw.2.1, hw.2.2.1, hw.2.2.2,
    hrec ω hw.1⟩

end KPZErgodicity
end
