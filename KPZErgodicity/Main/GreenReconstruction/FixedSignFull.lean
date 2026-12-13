module

public import KPZErgodicity.Main.GreenReconstruction.FixedSignSpatial
public import KPZErgodicity.Main.Busemann.OriginalRecoveryEvent
public import KPZErgodicity.Main.GreenReconstruction.ReconstructionAdditivity
public import KPZErgodicity.Frozen.Main.SignedCocycle.EqualSignDomain

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter

/-- At each fixed slope, both signs give the same cocycle at all endpoints.
This combines `original_noise_busemann_fixed_slope_spatial_sign_eq`,
`original_busemann_signed_recovery_event`, and `original_noise_busemann_additivity`.
The slope is chosen before the almost-everywhere event. -/
theorem original_noise_busemann_fixed_slope_sign_eq
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (B : HermiteSobolev.HDual → SignedCocycle)
    (hB : is_original_noise_busemann P.1 W Z B) (lam : ℝ) :
    ∀ᵐ ω ∂HermiteSobolev.completedMeasure P.1, lam ∈ equalSignDomain (B ω) := by
  let : IsProbabilityMeasure P.1 := P.property.1
  let : MeasurableSpace HermiteSobolev.HDual := HermiteSobolev.completedSigma P.1
  let : IsProbabilityMeasure (HermiteSobolev.completedMeasure P.1) := ⟨measure_univ (μ := P.1)⟩
  obtain ⟨E, hE, hEfull, hrec⟩ := original_busemann_signed_recovery_event P.1 W hW Z hZ B hB
  have hEae : ∀ᵐ ω ∂HermiteSobolev.completedMeasure P.1, ω ∈ E :=
    ae_iff.mpr ((prob_compl_eq_zero_iff hE).mpr hEfull)
  filter_upwards [original_noise_busemann_fixed_slope_spatial_sign_eq ι P W hW hrecall Z hZ B hB lam,
    hEae, original_noise_busemann_additivity P.1 W Z B hB] with ω hs hω ha
  -- Recovery identifies each forward-time value through the same spatial integrand.
  have hf (s x t y : ℝ) (hst : s < t) :
      B ω lam .minus ((s,x),(t,y)) = B ω lam .plus ((s,x),(t,y)) := by
    have hm := (hrec ω hω s t s x y lam .minus hst).2.2
    have hp := (hrec ω hω s t s x y lam .plus hst).2.2
    have hg : signedRecoveryIntegrand (Z ω) (B ω lam .minus) s x s t y hst =
        signedRecoveryIntegrand (Z ω) (B ω lam .plus) s x s t y hst := by
      funext w
      simp only [signedRecoveryIntegrand, hs s x w]
    apply Real.exp_injective
    rw [hm, hp, hg]
  -- Additivity supplies diagonal zero and reversal for the opposite time order.
  have hz (sig : BusemannSign) (s x : ℝ) : B ω lam sig ((s,x),(s,x)) = 0 := by
    have h := ha lam sig s x s x s x
    linarith
  have heq (s x t y : ℝ) :
      B ω lam .minus ((s,x),(t,y)) = B ω lam .plus ((s,x),(t,y)) := by
    rcases lt_trichotomy s t with hst | hst | hts
    · exact hf s x t y hst
    · subst t
      exact hs s x y
    · have hforward := hf t y s x hts
      have hm := ha lam .minus s x t y s x
      have hp := ha lam .plus s x t y s x
      rw [hz .minus] at hm
      rw [hz .plus] at hp
      linarith only [hm, hp, hforward]
  -- Equality of evaluations is equality of the continuous cocycles.
  change B ω lam .minus = B ω lam .plus
  ext ⟨⟨s,x⟩,⟨t,y⟩⟩
  exact heq s x t y

/-- For a fixed slope, the signs agree simultaneously at every pair of endpoints.
This evaluates `original_noise_busemann_fixed_slope_sign_eq`, which uses
`original_noise_busemann_fixed_slope_spatial_sign_eq`,
`original_busemann_signed_recovery_event`, and `original_noise_busemann_additivity`. -/
theorem original_noise_busemann_fixed_slope_sign_eq_at_endpoints
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (B : HermiteSobolev.HDual → SignedCocycle)
    (hB : is_original_noise_busemann P.1 W Z B) (lam : ℝ) :
    ∀ᵐ ω ∂HermiteSobolev.completedMeasure P.1, ∀ s x t y : ℝ,
      B ω lam .minus ((s,x),(t,y)) = B ω lam .plus ((s,x),(t,y)) := by
  filter_upwards [original_noise_busemann_fixed_slope_sign_eq ι P W hW hrecall Z hZ B hB lam] with ω hω
  intro s x t y
  exact congrArg (fun b : ContinuousCocycle => b ((s,x),(t,y))) hω

end KPZErgodicity
end
